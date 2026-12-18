#include <algorithm>
#include <atomic>
#include <cctype>
#include <cerrno>
#include <charconv>
#include <condition_variable>
#include <cstdio>
#include <cstring>
#include <ctime>
#include <dirent.h>
#include <fcntl.h>
#include <initializer_list>
#include <iostream>
#include <limits.h>
#include <mutex>
#include <queue>
#include <string>
#include <sys/ioctl.h>
#include <sys/sendfile.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <termios.h>
#include <thread>
#include <unistd.h>
#include <unordered_map>
#include <vector>

struct Entry {
  std::string name;
  std::string path;
  bool dir = false;
  bool exec = false;
  bool link = false;
  off_t size = 0;
  time_t mtime = 0;
  bool isText = false;
  bool isKnownText = false;
  bool isImg = false;
  bool isVid = false;
  bool isAud = false;
  bool isPdfFile = false;
};

struct Clipboard {
  std::string path;
  bool move = false;
  bool active = false;
};

// --- Globals ---
termios orig;
std::vector<Entry> entries;
std::vector<Entry> parentEntries;
std::vector<Entry> childEntries;
std::string childCachePath;
Clipboard clip;
std::string cwd;
std::string old_cwd;

size_t selected = 0;
size_t scroll = 0;
size_t prev_selected = static_cast<size_t>(-1);
size_t prev_scroll = static_cast<size_t>(-1);

std::vector<std::string> historyPath;
std::vector<size_t> historyCursor;
int rows = 0;
int cols = 0;
bool running = true;
bool commandMode = false;
bool helpMode = false;
bool showHidden = false;
std::string command;
std::atomic<bool> force_redraw{true};
std::string g_out;
bool confirmMode = false;
std::string confirmPrompt;

// --- Info Toggles ---
enum InfoMode { INFO_NONE, INFO_DATE, INFO_SIZE };
InfoMode infoMode = INFO_NONE;

// --- Background Worker State ---
std::unordered_map<std::string, off_t> dirSizeCache;
std::mutex sizeMutex;
std::queue<std::string> sizeQueue;
std::condition_variable sizeCv;
std::atomic<bool> workerRunning{true};
uint64_t sizeGeneration = 0;

// --- Directory Cache ---
std::unordered_map<std::string, std::vector<Entry>> dirCache;
const size_t DIR_CACHE_MAX = 64;

// --- Text Preview Cache ---
struct PreviewCacheEntry {
  time_t mtime = 0;
  off_t size = 0;
  std::vector<std::string> lines;
};
std::unordered_map<std::string, PreviewCacheEntry> previewCache;
const size_t PREVIEW_CACHE_MAX = 32;
const size_t PREVIEW_MAX_LINES = 512;
const size_t PREVIEW_MAX_BYTES = 8192;
std::string cached_preview_path;
std::vector<std::string> cached_preview_lines;

enum {
  KEY_NULL = 0,
  KEY_UP = 1000,
  KEY_DOWN,
  KEY_LEFT,
  KEY_RIGHT,
  KEY_ENTER,
  KEY_ESC,
  KEY_BACKSPACE
};

// --- Utilities ---
std::string join(const std::string &a, const std::string &b) {
  if (a.empty())
    return b;
  if (a.back() == '/')
    return a + b;
  return a + "/" + b;
}

std::string basename(const std::string &path) {
  if (path.empty() || path == "/")
    return "";
  size_t p = path.find_last_of('/');
  if (p == std::string::npos)
    return path;
  return path.substr(p + 1);
}

std::string dirName(const std::string &path) {
  size_t p = path.find_last_of('/');
  if (p == std::string::npos)
    return ".";
  if (p == 0)
    return "/";
  return path.substr(0, p);
}

std::string extension(const std::string &name) {
  size_t p = name.rfind('.');
  if (p == std::string::npos || p == 0)
    return "";
  std::string ext = name.substr(p + 1);
  std::transform(ext.begin(), ext.end(), ext.begin(),
                 [](unsigned char c) { return std::tolower(c); });
  return ext;
}

std::string formatSize(off_t size) {
  const char *units[] = {"B", "K", "M", "G", "T"};
  int u = 0;
  double s = size;
  while (s >= 1024.0 && u < 4) {
    s /= 1024.0;
    u++;
  }
  char buf[32];
  if (u == 0)
    snprintf(buf, sizeof(buf), "%d%s", (int)s, units[u]);
  else
    snprintf(buf, sizeof(buf), "%.1f%s", s, units[u]);
  return buf;
}

const std::string &formatDate(time_t mtime) {
  static std::unordered_map<time_t, std::string> dateCache;
  auto it = dateCache.find(mtime);
  if (it != dateCache.end())
    return it->second;
  if (dateCache.size() >= 512)
    dateCache.clear();
  char buf[64];
  struct tm tm_info;
  if (!localtime_r(&mtime, &tm_info) ||
      !strftime(buf, sizeof(buf), "%Y-%m-%d %H:%M", &tm_info)) {
    static const std::string fallback = "fecha desconocida";
    return fallback;
  }
  return dateCache[mtime] = buf;
}

// --- Recursive Size Calculation (Thread Safe) ---
bool skipSizePath(const std::string &p) {
  return p == "/proc" || p == "/sys" || p == "/dev" || p == "/run";
}

off_t getDirectorySizeRec(std::string &path_buf) {
  if (!workerRunning)
    return 0;
  DIR *dir = opendir(path_buf.c_str());
  if (!dir)
    return 0;

  off_t totalSize = 0;
  struct dirent *d;
  size_t orig_len = path_buf.size();

  while ((d = readdir(dir))) {
    if (!workerRunning)
      break;
    if (d->d_name[0] == '.' &&
        (d->d_name[1] == '\0' ||
         (d->d_name[1] == '.' && d->d_name[2] == '\0')))
      continue;

    if (path_buf.empty() || path_buf.back() != '/')
      path_buf.push_back('/');
    path_buf.append(d->d_name);

    if (skipSizePath(path_buf)) {
      path_buf.resize(orig_len);
      continue;
    }

    bool is_dir = d->d_type == DT_DIR;
    if (is_dir) {
      totalSize += getDirectorySizeRec(path_buf);
    } else if (d->d_type != DT_LNK) {
      struct stat st;
      if (d->d_type == DT_REG || d->d_type == DT_UNKNOWN) {
        if (lstat(path_buf.c_str(), &st) == 0) {
          if (S_ISDIR(st.st_mode))
            totalSize += getDirectorySizeRec(path_buf);
          else if (S_ISREG(st.st_mode))
            totalSize += st.st_size;
        }
      }
    }
    path_buf.resize(orig_len);
  }
  closedir(dir);
  return totalSize;
}

void invalidateSizeCache() {
  std::lock_guard<std::mutex> lock(sizeMutex);
  ++sizeGeneration;
  dirSizeCache.clear();
  std::queue<std::string> empty;
  sizeQueue.swap(empty);
}

// Hilo secundario para cálculo pesado sin bloquear la UI
void sizeWorkerThread() {
  while (workerRunning) {
    std::string path;
    uint64_t generation;
    {
      std::unique_lock<std::mutex> lock(sizeMutex);
      sizeCv.wait(lock, [] { return !sizeQueue.empty() || !workerRunning; });
      if (!workerRunning)
        break;
      path = sizeQueue.front();
      sizeQueue.pop();
      generation = sizeGeneration;
    }

    std::string buf;
    buf.reserve(PATH_MAX);
    buf = path;
    off_t total = getDirectorySizeRec(buf);
    if (!workerRunning)
      break;

    {
      std::lock_guard<std::mutex> lock(sizeMutex);
      if (generation == sizeGeneration)
        dirSizeCache[path] = total;
    }
    force_redraw = true;
  }
}

std::string getEntrySizeString(const Entry &e, bool enqueue = false) {
  if (!e.dir)
    return formatSize(e.size);

  std::lock_guard<std::mutex> lock(sizeMutex);
  auto it = dirSizeCache.find(e.path);
  if (it != dirSizeCache.end()) {
    if (it->second == -1)
      return ".....";
    return formatSize(it->second);
  }
  if (!enqueue)
    return "—";
  dirSizeCache[e.path] = -1;
  sizeQueue.push(e.path);
  sizeCv.notify_one();
  return "Calculando...";
}

bool hasExt(const std::string &e, std::initializer_list<const char *> list) {
  for (const char *x : list)
    if (e == x)
      return true;
  return false;
}
bool isImage(const std::string &e) {
  return hasExt(e, {"png", "jpg", "jpeg", "bmp", "gif", "webp", "tif", "tiff",
                    "ico", "avif"});
}
bool isText(const std::string &e) {
  return hasExt(e, {"txt", "cpp", "hpp", "c", "h", "cc", "hh", "cxx", "hxx",
                    "md", "markdown", "json", "toml", "yaml", "yml", "ini",
                    "conf", "cfg", "config", "sh", "bash", "zsh", "fish", "xml",
                    "html", "htm", "xhtml", "css", "scss", "sass", "less", "js",
                    "jsx", "mjs", "cjs", "ts", "tsx", "py", "rb", "rs", "go",
                    "java", "kt", "kts", "cs", "php", "pl", "pm", "lua", "vim",
                    "el", "clj", "hs", "ml", "sql", "csv", "tsv", "log", "diff",
                    "patch", "env", "service", "desktop", "cmake", "mk", "mak",
                    "ninja", "bat", "ps1", "asm", "s", "lisp", "r", "tex", "bib",
                    "rst", "org", "nix", "zig", "dart", "swift", "scala",
                    "gradle", "properties", "dockerfile", "just"});
}
bool isAudio(const std::string &e) {
  return hasExt(e, {"mp3", "ogg", "wav", "flac", "aac", "m4a", "opus", "wma"});
}
bool isVideo(const std::string &e) {
  return hasExt(e, {"mp4", "mkv", "avi", "mov", "webm", "m4v", "flv", "wmv",
                    "mpg", "mpeg", "3gp"});
}
bool isPdf(const std::string &e) { return e == "pdf"; }
bool equalsCI(const std::string &name, const char *lower) {
  size_t i = 0;
  for (; i < name.size() && lower[i]; ++i) {
    unsigned char c = (unsigned char)name[i];
    if (c >= 'A' && c <= 'Z')
      c += 'a' - 'A';
    if (c != (unsigned char)lower[i])
      return false;
  }
  return i == name.size() && lower[i] == '\0';
}
bool isKnownTextFile(const std::string &name) {
  static const char *names[] = {
      "makefile", "gnumakefile", "dockerfile", "containerfile", "vagrantfile",
      "justfile", "grub", "grub.cfg", "readme", "license", "copying", "todo",
      "changelog", "install", "news", "authors", "contributing", "security",
      "codeowners", ".bashrc", ".zshrc", ".profile", ".bash_profile",
      ".zprofile", ".gitignore", ".gitconfig", ".vimrc", ".xinitrc",
      ".xresources", ".inputrc", ".tmux.conf", ".npmrc", ".env"};
  for (const char *n : names)
    if (equalsCI(name, n))
      return true;
  return false;
}

void populatePrecomputed(Entry &e) {
  std::string ext = extension(e.name);
  e.isImg = isImage(ext);
  e.isText = isText(ext);
  e.isAud = isAudio(ext);
  e.isVid = isVideo(ext);
  e.isPdfFile = isPdf(ext);
  e.isKnownText = isKnownTextFile(e.name);
}

// --- Render Optimization Utilities ---
void appendInt(std::string &s, int v) {
  char buf[32];
  auto [p, ec] = std::to_chars(buf, buf + sizeof(buf), v);
  s.append(buf, p - buf);
}

void appendCursor(std::string &out, int r, int c) {
  out += "\x1b[";
  appendInt(out, r);
  out += ';';
  appendInt(out, c);
  out += 'H';
}

int utf8CharLen(unsigned char c) {
  if (c < 0x80)
    return 1;
  if ((c & 0xE0) == 0xC0)
    return 2;
  if ((c & 0xF0) == 0xE0)
    return 3;
  if ((c & 0xF8) == 0xF0)
    return 4;
  return 1;
}

int displayWidth(const std::string &str) {
  int w = 0;
  for (size_t i = 0; i < str.size();) {
    unsigned char c = (unsigned char)str[i];
    int len = utf8CharLen(c);
    if (i + len > str.size())
      len = 1;
    if (c >= 0x20 && c != 0x7f)
      w++;
    i += len;
  }
  return w;
}

size_t prefixBytesForWidth(const std::string &str, int max_width) {
  int w = 0;
  size_t i = 0;
  while (i < str.size() && w < max_width) {
    unsigned char c = (unsigned char)str[i];
    int len = utf8CharLen(c);
    if (i + len > str.size())
      len = 1;
    int cw = (c >= 0x20 && c != 0x7f) ? 1 : 0;
    if (w + cw > max_width)
      break;
    w += cw;
    i += len;
  }
  return i;
}

void appendTruncate(std::string &out, const std::string &str, int width) {
  if (width <= 0)
    return;
  int len = displayWidth(str);
  if (len > width) {
    if (width > 3) {
      out.append(str.data(), prefixBytesForWidth(str, width - 3));
      out.append("...");
    } else {
      out.append(str.data(), prefixBytesForWidth(str, width));
    }
  } else {
    out.append(str);
  }
}

void appendPadTruncate(std::string &out, const std::string &str, int width) {
  if (width <= 0)
    return;
  int len = displayWidth(str);
  if (len > width) {
    appendTruncate(out, str, width);
  } else {
    out.append(str);
    out.append(width - len, ' ');
  }
}

void appendHLine(std::string &out, int count) {
  static const std::string line = [] {
    std::string s;
    for (int i = 0; i < 1024; ++i)
      s += "─";
    return s;
  }();
  while (count > 0) {
    int n = std::min(count, 1024);
    out.append(line.data(), n * 3);
    count -= n;
  }
}

void appendEntryName(std::string &out, const Entry &e, int width, bool pad) {
  if (!e.dir) {
    if (pad)
      appendPadTruncate(out, e.name, width);
    else
      appendTruncate(out, e.name, width);
    return;
  }
  std::string s = e.name;
  s.push_back('/');
  if (pad)
    appendPadTruncate(out, s, width);
  else
    appendTruncate(out, s, width);
}

void appendFileHelp(std::string &out, const Entry &e, int line, int width) {
  static const char *img[] = {
      "Imagen", "────────────────────", "ENTER", "Abre con wachar",
      "",       "m",                    "Marca para mover", "",
      "c",      "Marca para copiar",    "",      "p",
      "Pegar",  "",                     ":r",    "Renombrar",
      "",       ":d",                   "Eliminar", "",
      "/",      "Buscar",               "",      "q",
      "Salir"};
  static const char *media[] = {
      "Multimedia", "────────────────────", "ENTER", "Abre con mpv",
      "",           "m",                    "Marca para mover", "",
      "c",          "Marca para copiar",    "",      "p",
      "Pegar",      "",                     ":r",    "Renombrar",
      "",           ":d",                   "Eliminar", "",
      "/",          "Buscar",               "",      "q",
      "Salir"};
  static const char *pdf[] = {
      "Documento PDF", "────────────────────", "ENTER", "Abre con zathura",
      "",              "m",                    "Marca para mover", "",
      "c",             "Marca para copiar",    "",      "p",
      "Pegar",         "",                     ":r",    "Renombrar",
      "",              ":d",                   "Eliminar", "",
      "/",             "Buscar",               "",      "q",
      "Salir"};
  static const char *other[] = {
      "Archivo", "────────────────────", "ENTER", "Sin visor",
      "",        "m",                    "Marca para mover", "",
      "c",       "Marca para copiar",    "",      "p",
      "Pegar",   "",                     ":r",    "Renombrar",
      "",        ":d",                   "Eliminar", "",
      "/",       "Buscar",               "",      "q",
      "Salir"};
  const char *const *arr = other;
  size_t count = sizeof(other) / sizeof(other[0]);
  if (e.isImg) {
    arr = img;
    count = sizeof(img) / sizeof(img[0]);
  } else if (e.isAud || e.isVid) {
    arr = media;
    count = sizeof(media) / sizeof(media[0]);
  } else if (e.isPdfFile) {
    arr = pdf;
    count = sizeof(pdf) / sizeof(pdf[0]);
  }
  if (line >= 0 && (size_t)line < count)
    appendTruncate(out, arr[line], width);
}

// --- POSIX System Implementations ---
int copy_file_posix(const char *src, const char *dst) {
  int in_fd = open(src, O_RDONLY);
  if (in_fd < 0)
    return -1;
  struct stat st;
  if (fstat(in_fd, &st) != 0) {
    close(in_fd);
    return -1;
  }
  int out_fd = open(dst, O_WRONLY | O_CREAT | O_TRUNC, st.st_mode & 0777);
  if (out_fd < 0) {
    close(in_fd);
    return -1;
  }
  off_t offset = 0;
  off_t remaining = st.st_size;
  bool ok = true;
  while (remaining > 0) {
    ssize_t n = sendfile(out_fd, in_fd, &offset, remaining);
    if (n < 0) {
      if (errno == EINTR)
        continue;
      ok = false;
      break;
    }
    if (n == 0)
      break;
    remaining -= n;
  }
  close(in_fd);
  if (close(out_fd) != 0)
    ok = false;
  return ok ? 0 : -1;
}

void copy_dir_posix(const std::string &src, const std::string &dst) {
  mkdir(dst.c_str(), 0755);
  DIR *dir = opendir(src.c_str());
  if (!dir)
    return;
  struct dirent *d;
  while ((d = readdir(dir))) {
    if (!strcmp(d->d_name, ".") || !strcmp(d->d_name, ".."))
      continue;
    std::string s = join(src, d->d_name);
    std::string t = join(dst, d->d_name);
    struct stat st;
    if (lstat(s.c_str(), &st) == 0) {
      if (S_ISDIR(st.st_mode))
        copy_dir_posix(s, t);
      else if (S_ISREG(st.st_mode))
        copy_file_posix(s.c_str(), t.c_str());
      else if (S_ISLNK(st.st_mode)) {
        char buf[PATH_MAX];
        ssize_t len = readlink(s.c_str(), buf, sizeof(buf) - 1);
        if (len > 0) {
          buf[len] = '\0';
          int ign = symlink(buf, t.c_str());
          (void)ign;
        }
      }
    }
  }
  closedir(dir);
}

void remove_all_posix(const std::string &path) {
  struct stat st;
  if (lstat(path.c_str(), &st) != 0)
    return;
  if (!S_ISDIR(st.st_mode)) {
    unlink(path.c_str());
    return;
  }
  DIR *dir = opendir(path.c_str());
  if (!dir)
    return;
  struct dirent *d;
  while ((d = readdir(dir))) {
    if (!strcmp(d->d_name, ".") || !strcmp(d->d_name, ".."))
      continue;
    std::string p = join(path, d->d_name);
    struct stat child;
    if (lstat(p.c_str(), &child) == 0) {
      if (S_ISDIR(child.st_mode))
        remove_all_posix(p);
      else
        unlink(p.c_str());
    }
  }
  closedir(dir);
  rmdir(path.c_str());
}

void fillEntryFromStat(Entry &e, const struct stat &st) {
  e.size = st.st_size;
  e.mtime = st.st_mtime;
  if (S_ISLNK(st.st_mode)) {
    e.link = true;
    struct stat tgt;
    if (stat(e.path.c_str(), &tgt) == 0) {
      e.dir = S_ISDIR(tgt.st_mode);
      e.exec = (tgt.st_mode & S_IXUSR) && !e.dir;
      e.size = tgt.st_size;
      e.mtime = tgt.st_mtime;
    }
  } else {
    e.dir = S_ISDIR(st.st_mode);
    e.exec = (st.st_mode & S_IXUSR) && !e.dir;
  }
}

Entry createEntryFromPath(const std::string &path) {
  Entry e;
  e.name = basename(path);
  e.path = path;
  struct stat st;
  if (lstat(path.c_str(), &st) == 0)
    fillEntryFromStat(e, st);
  populatePrecomputed(e);
  return e;
}

// --- Terminal & Input ---
void disableRaw() {
  tcsetattr(STDIN_FILENO, TCSAFLUSH, &orig);
  ssize_t ign = write(STDOUT_FILENO, "\x1b[?25h\x1b[0m", 10);
  (void)ign;
}

void enableRaw() {
  static bool atexitSet = false;
  tcgetattr(STDIN_FILENO, &orig);
  if (!atexitSet) {
    atexit(disableRaw);
    atexitSet = true;
  }
  termios raw = orig;
  raw.c_iflag &= ~(BRKINT | ICRNL | INPCK | ISTRIP | IXON);
  raw.c_oflag &= ~(OPOST);
  raw.c_cflag |= CS8;
  raw.c_lflag &= ~(ECHO | ICANON | IEXTEN | ISIG);
  raw.c_cc[VMIN] = 0;
  raw.c_cc[VTIME] = 1;
  tcsetattr(STDIN_FILENO, TCSAFLUSH, &raw);
}

void updateSize() {
  winsize ws{};
  if (ioctl(STDOUT_FILENO, TIOCGWINSZ, &ws) != 0 || ws.ws_row == 0 ||
      ws.ws_col == 0) {
    if (rows == 0) {
      rows = 24;
      cols = 80;
    }
    return;
  }
  if (rows != ws.ws_row || cols != ws.ws_col)
    force_redraw = true;
  rows = ws.ws_row;
  cols = ws.ws_col;
  if (rows < 7)
    rows = 7;
  if (cols < 20)
    cols = 20;
}

int readKey() {
  char c;
  while (read(STDIN_FILENO, &c, 1) != 1) {
    if (force_redraw)
      return KEY_NULL;
  }
  if (c == 13)
    return KEY_ENTER;
  if (c == 127)
    return KEY_BACKSPACE;
  if (c != 27)
    return c;

  char seq[3];
  if (read(STDIN_FILENO, &seq[0], 1) != 1)
    return KEY_ESC;
  if (read(STDIN_FILENO, &seq[1], 1) != 1)
    return KEY_ESC;
  if (seq[0] == '[') {
    switch (seq[1]) {
    case 'A':
      return KEY_UP;
    case 'B':
      return KEY_DOWN;
    case 'C':
      return KEY_RIGHT;
    case 'D':
      return KEY_LEFT;
    }
  }
  return KEY_ESC;
}

// --- Directory Logic ---
bool cmp(const Entry &a, const Entry &b) {
  if (a.dir != b.dir)
    return a.dir > b.dir;
  return a.name < b.name;
}

std::vector<Entry> readDirRaw(const std::string &path) {
  std::vector<Entry> res;
  DIR *dir = opendir(path.c_str());
  if (!dir)
    return res;

  res.reserve(64);
  dirent *d;
  while ((d = readdir(dir))) {
    if (d->d_name[0] == '.' &&
        (d->d_name[1] == '\0' ||
         (d->d_name[1] == '.' && d->d_name[2] == '\0')))
      continue;
    Entry e;
    e.name = d->d_name;
    e.path = join(path, e.name);
    struct stat st;
    if (lstat(e.path.c_str(), &st) == 0)
      fillEntryFromStat(e, st);
    populatePrecomputed(e);
    res.push_back(std::move(e));
  }
  closedir(dir);
  std::sort(res.begin(), res.end(), cmp);
  return res;
}

const std::vector<Entry> &getDirListing(const std::string &path) {
  auto it = dirCache.find(path);
  if (it != dirCache.end())
    return it->second;
  if (dirCache.size() >= DIR_CACHE_MAX)
    dirCache.clear();
  auto [inserted, _] = dirCache.emplace(path, readDirRaw(path));
  return inserted->second;
}

void invalidateDirCache() { dirCache.clear(); }

std::vector<Entry> readDir(const std::string &path) {
  const auto &all = getDirListing(path);
  if (showHidden)
    return all;
  std::vector<Entry> res;
  res.reserve(all.size());
  for (const auto &e : all) {
    if (!e.name.empty() && e.name[0] != '.')
      res.push_back(e);
  }
  return res;
}

std::vector<Entry> readPreviewDir(const std::string &path, int max_items) {
  std::vector<Entry> res;
  if (max_items <= 0)
    return res;
  const auto &all = getDirListing(path);
  res.reserve(std::min(all.size(), (size_t)max_items));
  for (const auto &e : all) {
    if (!showHidden && !e.name.empty() && e.name[0] == '.')
      continue;
    res.push_back(e);
    if (res.size() >= (size_t)max_items)
      break;
  }
  return res;
}

void load() {
  entries = readDir(cwd);
  if (cwd != "/")
    parentEntries = readDir(join(cwd, ".."));
  else
    parentEntries.clear();
  childCachePath = "";
  cached_preview_path = "";
  if (selected >= entries.size())
    selected = entries.empty() ? 0 : entries.size() - 1;
  if (scroll > selected)
    scroll = selected;
  force_redraw = true;
}

void clear() {
  ssize_t ign = write(STDOUT_FILENO, "\x1b[H\x1b[2J", 7);
  (void)ign;
  force_redraw = true;
}

// --- Rendering ---
void drawPath(std::string &out) {
  std::string s = cwd;
  const char *home = getenv("HOME");
  if (home && home[0]) {
    std::string h = home;
    while (h.size() > 1 && h.back() == '/')
      h.pop_back();
    if (s == h || (s.rfind(h, 0) == 0 && s.size() > h.size() &&
                   s[h.size()] == '/'))
      s = "~" + s.substr(h.size());
  }
  int max_len = cols - 4;
  if (max_len < 1)
    max_len = 1;

  appendCursor(out, 1, 1);
  out += "\x1b[90m  ";
  appendTruncate(out, s, max_len);
  out += "\x1b[0m\x1b[K";

  appendCursor(out, 2, 1);
  out += "\x1b[90m";
  appendHLine(out, cols);
  out += "\x1b[0m\x1b[K";
}

void drawEntries(std::string &out, bool partial) {
  int visible = rows - 5;
  if (selected < scroll)
    scroll = selected;
  if (selected >= scroll + visible)
    scroll = selected - visible + 1;

  bool multi = cols >= 80;
  int w1 = multi ? cols * 0.30 : 0;
  int w3 = multi ? cols * 0.40 : 0;
  int w2 = cols - w1 - w3;

  size_t parentSelected = 0;
  size_t parentScroll = 0;

  if (multi && cwd != "/") {
    std::string currentDirName = basename(cwd);
    for (size_t i = 0; i < parentEntries.size(); i++) {
      if (parentEntries[i].name == currentDirName) {
        parentSelected = i;
        break;
      }
    }
    parentScroll = parentSelected;
    if (parentScroll + visible > parentEntries.size()) {
      parentScroll = parentEntries.size() > (size_t)visible
                         ? parentEntries.size() - visible
                         : 0;
    }
    if (parentSelected >= parentScroll + visible)
      parentScroll = parentSelected - visible + 1;
    if (parentSelected < parentScroll)
      parentScroll = parentSelected;
  }

  if (multi && !entries.empty() && entries[selected].dir) {
    if (entries[selected].path != childCachePath) {
      childCachePath = entries[selected].path;
      childEntries = readPreviewDir(childCachePath, rows);
    }
  }

  for (int i = 0; i < visible; i++) {
    int row = i + 3;
    bool is_old_sel = (i + scroll == prev_selected);
    bool is_new_sel = (i + scroll == selected);
    bool update_mid = !partial || is_old_sel || is_new_sel;

    if (!partial) {
      appendCursor(out, row, 1);
      out += "\x1b[K";
    }

    // Parent Pane
    if (multi && !partial) {
      appendCursor(out, row, 2);
      if (cwd != "/" && i + parentScroll < parentEntries.size()) {
        auto &e = parentEntries[i + parentScroll];
        const char *color = "\x1b[38;5;250m";
        if (e.dir)
          color = "\x1b[1;37m";
        else if (e.link)
          color = "\x1b[1;36m";
        else if (e.exec)
          color = "\x1b[1;32m";

        if (i + parentScroll == parentSelected)
          out += "\x1b[7m";
        out += color;
        appendEntryName(out, e, w1 - 2, true);
        out += "\x1b[0m";
      } else {
        out.append(w1 - 2, ' ');
      }
      appendCursor(out, row, w1);
      out += "\x1b[90m│\x1b[0m";
    }

    // Middle Pane
    if (update_mid) {
      int c_start = multi ? w1 + 2 : 2;
      int c_width = multi ? w2 - 2 : cols - 4;
      appendCursor(out, row, c_start);

      if (i + scroll < entries.size()) {
        auto &e = entries[i + scroll];
        const char *color = "\x1b[0m";
        if (e.dir)
          color = "\x1b[1;34m";
        else if (e.link)
          color = "\x1b[1;36m";
        else if (e.exec)
          color = "\x1b[1;35m";

        if (i + scroll == selected)
          out += "\x1b[47;30m";
        else
          out += color;

        std::string extra_info;
        if (infoMode == INFO_SIZE) {
          extra_info = getEntrySizeString(e, true);
        } else if (infoMode == INFO_DATE && !e.dir) {
          extra_info = formatDate(e.mtime);
        }

        int extra_w = extra_info.empty() ? 0 : displayWidth(extra_info);
        if (!extra_info.empty() && c_width > extra_w + 2) {
          int name_width = c_width - extra_w - 1;
          appendEntryName(out, e, name_width, true);

          if (i + scroll == selected) {
            out += " \x1b[35;47m";
          } else {
            out += " \x1b[35m";
          }
          out += extra_info;
        } else {
          appendEntryName(out, e, c_width, true);
        }
        out += "\x1b[0m";
      } else {
        out.append(c_width, ' ');
      }
    }

    // Child/Preview Pane
    if (multi) {
      int r_start = w1 + w2 + 2;
      int r_width = w3 - 2;

      if (!partial) {
        appendCursor(out, row, w1 + w2);
        out += "\x1b[90m│\x1b[0m";
      }
      appendCursor(out, row, r_start);
      out += "\x1b[K";

      if (!entries.empty()) {
        auto &e = entries[selected];
        if (e.dir) {
          if (i < (int)childEntries.size()) {
            auto &ce = childEntries[i];
            const char *color = "\x1b[0m";
            if (ce.dir)
              color = "\x1b[1;34m";
            else if (ce.link)
              color = "\x1b[1;36m";
            else if (ce.exec)
              color = "\x1b[1;32m";
            out += color;
            appendEntryName(out, ce, r_width, false);
            out += "\x1b[0m";
          }
        } else if (!e.isText && !e.isKnownText) {
          appendFileHelp(out, e, i, r_width);
        }
      }
    }
  }

  // Text Preview System (Alineado a 3 dígitos con separador " │ ")
  if (multi && !entries.empty()) {
    auto &e = entries[selected];
    if (!e.dir && (e.isText || e.isKnownText)) {
      int r_start = w1 + w2 + 2;
      int r_width = w3 - 2;

      if (e.path != cached_preview_path) {
        cached_preview_path = e.path;
        cached_preview_lines.clear();
        auto it = previewCache.find(e.path);
        bool valid = it != previewCache.end() &&
                     it->second.mtime == e.mtime && it->second.size == e.size;
        if (!valid) {
          if (previewCache.size() >= PREVIEW_CACHE_MAX)
            previewCache.clear();
          PreviewCacheEntry pc;
          pc.mtime = e.mtime;
          pc.size = e.size;
          int fd = open(e.path.c_str(), O_RDONLY);
          if (fd != -1) {
            char buf[8192];
            ssize_t n = read(fd, buf, sizeof(buf));
            close(fd);
            if (n > 0) {
              size_t limit = std::min((size_t)n, PREVIEW_MAX_BYTES);
              std::string cur;
              for (size_t b = 0; b < limit &&
                                 pc.lines.size() < PREVIEW_MAX_LINES;
                   b++) {
                if (buf[b] == '\n') {
                  pc.lines.push_back(cur);
                  cur.clear();
                } else if (buf[b] != '\r') {
                  cur += buf[b];
                }
              }
              if (!cur.empty() && pc.lines.size() < PREVIEW_MAX_LINES)
                pc.lines.push_back(cur);
            }
          }
          it = previewCache.emplace(e.path, std::move(pc)).first;
        }
        cached_preview_lines = it->second.lines;
      }

      for (size_t l = 0; l < cached_preview_lines.size() && l < (size_t)visible;
           l++) {
        appendCursor(out, l + 3, r_start);

        char num_buf[16];
        auto [p, ec] = std::to_chars(num_buf, num_buf + sizeof(num_buf), l + 1);
        int num_len = (int)(p - num_buf);
        int pad = 3 - num_len;

        out += "\x1b[90m";
        if (pad > 0)
          out.append(pad, ' ');
        out.append(num_buf, num_len);
        out += " │ \x1b[0m";
        appendTruncate(out, cached_preview_lines[l],
                       r_width > 6 ? r_width - 6 : 0);
        out += "\x1b[K";
      }
    }
  }
}

void drawStatus(std::string &out) {
  appendCursor(out, rows - 2, 1);
  out += "\x1b[90m";
  appendHLine(out, cols);
  out += "\x1b[0m\x1b[K";

  appendCursor(out, rows - 1, 1);
  out += "\x1b[K";
  if (!entries.empty()) {
    auto &e = entries[selected];
    std::string date = formatDate(e.mtime);
    std::string info = "  Tamaño: " +
                       getEntrySizeString(e, infoMode == INFO_SIZE) +
                       "  │  Modificado: " + date;
    out += "\x1b[35m";
    appendTruncate(out, info, cols);
    out += "\x1b[0m";
  }

  appendCursor(out, rows, 1);
  out += "\x1b[K";

  if (confirmMode) {
    out += "\x1b[1;33m  ";
    appendTruncate(out, confirmPrompt, std::max(1, cols - 2));
    out += "\x1b[0m";
    return;
  }

  std::string left = "  ";
  if (commandMode) {
    if (!command.empty() && command[0] == '/')
      left += "SEARCH " + command;
    else
      left += "COMMAND :" + command;
  } else {
    left += "NORMAL";
  }

  std::string right;
  appendInt(right, entries.empty() ? 0 : selected + 1);
  right += "/";
  appendInt(right, entries.size());
  right += "  ";

  int right_w = displayWidth(right);
  int right_pos = cols - right_w + 1;
  if (right_pos < 1)
    right_pos = 1;

  int max_left = std::max(0, right_pos - 2);
  out += "\x1b[1m";
  appendTruncate(out, left, max_left);
  out += "\x1b[0m";

  std::string mid;
  if (clip.active)
    mid = (clip.move ? "[MOVE] " : "[COPY] ") + basename(clip.path);

  if (!mid.empty()) {
    int mid_w = displayWidth(mid);
    int mid_pos = (cols / 2) - (mid_w / 2);
    int left_w = std::min(displayWidth(left), max_left);
    if (mid_pos > left_w + 2 && mid_pos + mid_w < right_pos) {
      appendCursor(out, rows, mid_pos);
      out += "\x1b[33m";
      appendTruncate(out, mid, cols - mid_pos);
      out += "\x1b[0m";
    }
  }
  appendCursor(out, rows, right_pos);
  out += "\x1b[1m" + right + "\x1b[0m";
}

void drawHelp(std::string &out) {
  out += "\x1b[H\x1b[2J";
  int r = 1;
  auto line = [&](const std::string &text, const char *color = nullptr) {
    if (r > rows)
      return;
    appendCursor(out, r++, 1);
    out += "\x1b[K";
    if (color)
      out += color;
    appendTruncate(out, text, cols - 1);
    if (color)
      out += "\x1b[0m";
  };
  line("  AYUDA", "\x1b[1m");
  {
    appendCursor(out, r++, 1);
    out += "\x1b[90m";
    appendHLine(out, cols);
    out += "\x1b[0m\x1b[K";
  }
  line("");
  line("  NAVEGACIÓN");
  line("");
  line("  ↑ ↓     Mover selección");
  line("  ←       Volver");
  line("  →       Entrar directorio");
  line("  ENTER   Abrir archivo");
  line("");
  line("  COMANDOS");
  line("");
  line("  :       Entrar en modo comando");
  line("  :n      Crear archivo");
  line("  :r      Renombrar");
  line("  :d      Eliminar (pide confirmación)");
  line("  m       Mover");
  line("  c       Copiar");
  line("  p       Pegar elemento marcado");
  line("  /       Buscar recursivamente");
  line("  //      Buscar desde origen");
  line("  u       Ver última fecha de modificación");
  line("  s       Ver tamaño (suma recursiva en carpetas)");
  line("  h       Mostrar/Ocultar archivos ocultos");
  line("  r       Recargar directorio");
  line("  ?       Ver esta ayuda");
  line("  q       Salir");
  line("  ESC     Cancelar");
  line("");
  line("  PROGRAMAS UTILIZADOS");
  line("");
  const char *progs[][2] = {
      {"Texto", "nvim"},   {"C/C++", "nvim"},      {"Markdown", "nvim"},
      {"JSON", "nvim"},    {"YAML", "nvim"},       {"XML", "nvim"},
      {"HTML", "nvim"},    {"Makefile", "nvim"},   {"README", "nvim"},
      {"LICENSE", "nvim"}, {"Imágenes", "wachar"}, {"PDF", "zathura"},
      {"Vídeo", "mpv"},    {"Audio", "mpv"}};
  for (const auto &p : progs) {
    line(std::string("  ") + p[0]);
    line(std::string("    ") + p[1]);
    line("");
  }
}

void refresh() {
  updateSize();
  g_out.clear();
  if (g_out.capacity() < 32768)
    g_out.reserve(32768);

  g_out += "\x1b[?25l";

  if (helpMode) {
    drawHelp(g_out);
  } else {
    bool partial = !force_redraw && (scroll == prev_scroll) && (cwd == old_cwd);

    if (!partial)
      drawPath(g_out);
    drawEntries(g_out, partial);
    drawStatus(g_out);
  }

  ssize_t ign = write(STDOUT_FILENO, g_out.data(), g_out.size());
  (void)ign;

  if (!helpMode) {
    prev_selected = selected;
    prev_scroll = scroll;
    old_cwd = cwd;
  }
  force_redraw = false;
}

void clearClipboard() {
  if (!clip.active)
    return;
  clip.active = false;
  clip.move = false;
  clip.path.clear();
  force_redraw = true;
}

void reload() {
  invalidateDirCache();
  invalidateSizeCache();
  previewCache.clear();
  load();
  if (entries.empty()) {
    selected = 0;
    scroll = 0;
    return;
  }
  if (selected >= entries.size())
    selected = entries.size() - 1;
}

bool isInsidePath(const std::string &parent, const std::string &child) {
  if (parent == "/")
    return child.size() > 1 && child[0] == '/';
  return child.size() > parent.size() &&
         child.compare(0, parent.size(), parent) == 0 &&
         child[parent.size()] == '/';
}

int copy_symlink_posix(const std::string &src, const std::string &dst) {
  char buf[PATH_MAX];
  ssize_t len = readlink(src.c_str(), buf, sizeof(buf) - 1);
  if (len <= 0)
    return -1;
  buf[len] = '\0';
  return symlink(buf, dst.c_str());
}

void paste() {
  if (!clip.active)
    return;
  std::string dst = join(cwd, basename(clip.path));
  if (clip.path == dst || access(dst.c_str(), F_OK) == 0)
    return;

  struct stat st;
  if (lstat(clip.path.c_str(), &st) != 0)
    return;

  bool success = false;
  if (clip.move) {
    if (rename(clip.path.c_str(), dst.c_str()) == 0) {
      success = true;
      clearClipboard();
    }
  } else if (S_ISLNK(st.st_mode)) {
    success = copy_symlink_posix(clip.path, dst) == 0;
  } else if (S_ISDIR(st.st_mode)) {
    if (isInsidePath(clip.path, dst))
      return;
    copy_dir_posix(clip.path, dst);
    success = true;
  } else {
    success = copy_file_posix(clip.path.c_str(), dst.c_str()) == 0;
  }

  if (success) {
    invalidateDirCache();
    invalidateSizeCache();
    entries.push_back(createEntryFromPath(dst));
    std::sort(entries.begin(), entries.end(), cmp);
    for (size_t i = 0; i < entries.size(); ++i) {
      if (entries[i].path == dst) {
        selected = i;
        break;
      }
    }
    force_redraw = true;
  }
}

bool recSearch(std::string &path_buf, size_t rel_idx, const std::string &query,
               std::string &result) {
  DIR *dir = opendir(path_buf.c_str());
  if (!dir)
    return false;
  struct dirent *d;
  size_t orig_len = path_buf.size();

  while ((d = readdir(dir))) {
    if (d->d_name[0] == '.' &&
        (d->d_name[1] == '\0' ||
         (d->d_name[1] == '.' && d->d_name[2] == '\0')))
      continue;

    if (path_buf.empty() || path_buf.back() != '/')
      path_buf.push_back('/');
    path_buf.append(d->d_name);
    if (skipSizePath(path_buf)) {
      path_buf.resize(orig_len);
      continue;
    }

    const char *rel_path = path_buf.c_str() + rel_idx;
    if (strstr(rel_path, query.c_str())) {
      result = path_buf;
      closedir(dir);
      return true;
    }

    bool is_dir = d->d_type == DT_DIR;
    if (!is_dir && d->d_type == DT_UNKNOWN) {
      struct stat st;
      is_dir = lstat(path_buf.c_str(), &st) == 0 && S_ISDIR(st.st_mode);
    }
    if (is_dir) {
      if (recSearch(path_buf, rel_idx, query, result)) {
        closedir(dir);
        return true;
      }
    }
    path_buf.resize(orig_len);
  }
  closedir(dir);
  return false;
}

bool recursiveSearch(const std::string &root, const std::string &query,
                     std::string &result) {
  std::string buf;
  buf.reserve(PATH_MAX);
  buf = root;
  size_t rel_idx = root.empty() ? 0 : root.length() + 1;
  if (root == "/")
    rel_idx = 1;
  return recSearch(buf, rel_idx, query, result);
}

void updateCwd() {
  char buf[PATH_MAX];
  if (getcwd(buf, sizeof(buf)))
    cwd = buf;
}

void search() {
  std::string text;
  std::string orig_cwd = cwd;
  size_t orig_selected = selected;
  std::string orig_search_root =
      entries.empty() ? cwd
                      : (entries[selected].dir ? entries[selected].path : cwd);
  std::string search_root = orig_search_root;
  bool double_slash = false;
  bool in_orig = true;
  force_redraw = true;

  auto clampScroll = [&]() {
    int visible = rows - 5;
    if (selected >= entries.size())
      selected = entries.empty() ? 0 : entries.size() - 1;
    if (selected < scroll)
      scroll = selected;
    if (selected >= scroll + (size_t)visible)
      scroll = selected - visible + 1;
  };
  auto restoreOrig = [&]() {
    if (!in_orig) {
      if (cwd != orig_cwd && chdir(orig_cwd.c_str()) == 0) {
        updateCwd();
        load();
      }
      in_orig = true;
    }
    selected = orig_selected;
    clampScroll();
  };

  while (true) {
    commandMode = true;
    command = (double_slash ? "//" : "/") + text;
    refresh();
    int k = readKey();
    if (k == KEY_NULL)
      continue;

    if (k == KEY_ESC) {
      commandMode = false;
      command.clear();
      restoreOrig();
      force_redraw = true;
      return;
    }
    if (k == KEY_ENTER) {
      commandMode = false;
      command.clear();
      force_redraw = true;
      return;
    }
    if (k == KEY_BACKSPACE) {
      if (!text.empty()) {
        text.pop_back();
        force_redraw = true;
      } else if (double_slash) {
        double_slash = false;
        search_root = orig_search_root;
        force_redraw = true;
      }
    } else if (k >= 32 && k < 127) {
      if (text.empty() && k == '/' && !double_slash) {
        double_slash = true;
        search_root = orig_cwd;
        force_redraw = true;
        continue;
      }
      text.push_back((char)k);
      force_redraw = true;
    }

    if (force_redraw) {
      if (!text.empty()) {
        std::string found_path;
        if (recursiveSearch(search_root, text, found_path)) {
          std::string dir = dirName(found_path);
          if (cwd != dir && chdir(dir.c_str()) == 0) {
            updateCwd();
            load();
            in_orig = (cwd == orig_cwd);
          }
          std::string fname = basename(found_path);
          size_t found = entries.size();
          for (size_t i = 0; i < entries.size(); i++) {
            if (entries[i].name == fname) {
              found = i;
              break;
            }
          }
          if (found < entries.size()) {
            selected = found;
            clampScroll();
          }
        } else {
          restoreOrig();
        }
      } else {
        restoreOrig();
      }
    }
  }
}

void runCommand();

void commandInput() {
  command.clear();
  commandMode = true;
  force_redraw = true;
  while (commandMode) {
    refresh();
    int k = readKey();
    if (k == KEY_NULL)
      continue;

    if (k == KEY_ESC) {
      commandMode = false;
      force_redraw = true;
      return;
    }
    if (k == KEY_BACKSPACE) {
      if (!command.empty()) {
        command.pop_back();
        force_redraw = true;
      }
      continue;
    }
    if (k == KEY_ENTER) {
      commandMode = false;
      runCommand();
      command.clear();
      force_redraw = true;
      return;
    }
    if (k >= 32 && k < 127) {
      command.push_back((char)k);
      force_redraw = true;
    }
  }
}

bool askConfirm(const std::string &prompt) {
  confirmPrompt = prompt;
  confirmMode = true;
  force_redraw = true;
  while (true) {
    refresh();
    int k = readKey();
    if (k == KEY_NULL)
      continue;
    confirmMode = false;
    confirmPrompt.clear();
    force_redraw = true;
    return k == 'y' || k == 'Y';
  }
}

bool validName(const std::string &name) {
  return !name.empty() && name != "." && name != ".." &&
         name.find('/') == std::string::npos;
}

void cmdNew(const std::string &name) {
  if (!validName(name))
    return;
  std::string target = join(cwd, name);
  int fd = open(target.c_str(), O_WRONLY | O_CREAT | O_EXCL, 0644);
  if (fd != -1) {
    close(fd);
    invalidateDirCache();
    invalidateSizeCache();
    entries.push_back(createEntryFromPath(target));
    std::sort(entries.begin(), entries.end(), cmp);
    for (size_t i = 0; i < entries.size(); ++i) {
      if (entries[i].name == name) {
        selected = i;
        break;
      }
    }
    force_redraw = true;
  }
}

void cmdRename(const std::string &name) {
  if (entries.empty() || !validName(name) || name == entries[selected].name)
    return;
  std::string old_path = entries[selected].path;
  std::string target = join(cwd, name);
  if (access(target.c_str(), F_OK) == 0)
    return;
  if (rename(old_path.c_str(), target.c_str()) == 0) {
    if (clip.active && clip.path == old_path)
      clip.path = target;
    entries[selected].name = name;
    entries[selected].path = target;
    populatePrecomputed(entries[selected]);
    std::sort(entries.begin(), entries.end(), cmp);
    for (size_t i = 0; i < entries.size(); ++i) {
      if (entries[i].name == name) {
        selected = i;
        break;
      }
    }
    invalidateDirCache();
    invalidateSizeCache();
    previewCache.clear();
    cached_preview_path.clear();
    childCachePath.clear();
    force_redraw = true;
  }
}

void cmdDelete() {
  if (entries.empty())
    return;
  const Entry &sel = entries[selected];
  std::string path = sel.path;
  std::string name = sel.name;
  struct stat st;
  if (lstat(path.c_str(), &st) != 0)
    return;
  bool real_dir = S_ISDIR(st.st_mode) && !S_ISLNK(st.st_mode);
  std::string prompt =
      real_dir ? "¿Eliminar directorio '" + name + "' y todo su contenido? [y/N] "
               : "¿Eliminar '" + name + "'? [y/N] ";
  if (!askConfirm(prompt))
    return;

  if (real_dir)
    remove_all_posix(path);
  else
    unlink(path.c_str());

  if (clip.active && (clip.path == path || isInsidePath(path, clip.path)))
    clearClipboard();
  entries.erase(entries.begin() + selected);
  if (selected >= entries.size() && !entries.empty())
    selected = entries.size() - 1;
  else if (entries.empty())
    selected = 0;
  invalidateDirCache();
  invalidateSizeCache();
  previewCache.erase(path);
  cached_preview_path.clear();
  childCachePath.clear();
  force_redraw = true;
}

void runCommand() {
  if (command.empty())
    return;
  size_t arg_pos = command.find(' ');
  auto arg = [&]() -> std::string {
    if (arg_pos == std::string::npos)
      return "";
    size_t p = arg_pos + 1;
    while (p < command.size() && command[p] == ' ')
      p++;
    return command.substr(p);
  };
  if (command == "d") {
    cmdDelete();
    return;
  }
  if (command == "q") {
    running = false;
    return;
  }
  if (command == "reload") {
    reload();
    return;
  }
  if (command[0] == 'n' && arg_pos == 1) {
    cmdNew(arg());
    return;
  }
  if (command[0] == 'r' && arg_pos == 1) {
    cmdRename(arg());
    return;
  }
}

void launch(const char *prog, const std::string &file) {
  disableRaw();
  pid_t pid = fork();
  if (pid == 0) {
    execlp(prog, prog, file.c_str(), nullptr);
    _exit(1);
  }
  waitpid(pid, nullptr, 0);
  enableRaw();
  invalidateDirCache();
  invalidateSizeCache();
  previewCache.clear();
  load();
  force_redraw = true;
}

void enter() {
  if (entries.empty() || !entries[selected].dir)
    return;
  std::string target = entries[selected].name;
  historyPath.push_back(cwd);
  historyCursor.push_back(selected);
  if (chdir(target.c_str()) == 0) {
    parentEntries = std::move(entries);
    updateCwd();
    selected = 0;
    scroll = 0;
    entries = readDir(cwd);
    childCachePath = "";
    cached_preview_path = "";
    force_redraw = true;
  } else {
    historyPath.pop_back();
    historyCursor.pop_back();
  }
}

void back() {
  if (cwd == "/")
    return;
  std::string old = cwd;
  if (chdir("..") != 0)
    return;

  entries = std::move(parentEntries);
  updateCwd();

  if (cwd != "/")
    parentEntries = readDir(join(cwd, ".."));
  else
    parentEntries.clear();

  childCachePath = "";
  cached_preview_path = "";
  force_redraw = true;

  if (!historyPath.empty() && historyPath.back() == cwd) {
    selected = historyCursor.back();
    historyPath.pop_back();
    historyCursor.pop_back();
  } else {
    for (size_t i = 0; i < entries.size(); i++) {
      if (entries[i].path == old) {
        selected = i;
        break;
      }
    }
  }
  if (selected >= entries.size())
    selected = entries.empty() ? 0 : entries.size() - 1;
  if (scroll > selected)
    scroll = selected;
}

void markMove() {
  if (entries.empty())
    return;
  clip.path = entries[selected].path;
  clip.move = true;
  clip.active = true;
  force_redraw = true;
}

void markCopy() {
  if (entries.empty())
    return;
  clip.path = entries[selected].path;
  clip.move = false;
  clip.active = true;
  force_redraw = true;
}

void open() {
  if (entries.empty())
    return;
  auto &e = entries[selected];
  if (e.dir) {
    enter();
    return;
  }

  const char *prog = nullptr;
  if (e.isImg)
    prog = "wachar";
  else if (e.isText || e.isKnownText)
    prog = "nvim";
  else if (e.isAud || e.isVid)
    prog = "mpv";
  else if (e.isPdfFile)
    prog = "zathura";

  if (prog)
    launch(prog, e.path);
}

void loop() {
  while (running) {
    refresh();
    int k = readKey();
    if (k == KEY_NULL)
      continue;

    if (helpMode) {
      if (k == '?' || k == 'h' || k == KEY_ESC || k == 'q') {
        if (k == 'q')
          running = false;
        helpMode = false;
        clear();
      }
      continue;
    }

    switch (k) {
    case '?':
      helpMode = true;
      force_redraw = true;
      break;
    case 'q':
      running = false;
      break;
    case '/':
      search();
      break;
    case KEY_ESC:
      clearClipboard();
      break;
    case 'r':
      reload();
      break;
    case ':':
      commandInput();
      break;
    case 'm':
      markMove();
      break;
    case 'c':
      markCopy();
      break;
    case 'p':
      paste();
      break;
    case 'h': {
      std::string curName;
      bool wasDir = false;
      if (!entries.empty()) {
        curName = entries[selected].name;
        wasDir = entries[selected].dir;
      }
      showHidden = !showHidden;
      load();
      if (!curName.empty()) {
        bool found = false;
        for (size_t i = 0; i < entries.size(); ++i) {
          if (entries[i].name == curName && entries[i].dir == wasDir) {
            selected = i;
            found = true;
            break;
          }
        }
        if (!found && selected >= entries.size()) {
          selected = entries.empty() ? 0 : entries.size() - 1;
        }
      }
      force_redraw = true;
      break;
    }
    case 'u':
      infoMode = (infoMode == INFO_DATE) ? INFO_NONE : INFO_DATE;
      force_redraw = true;
      break;
    case 's':
      infoMode = (infoMode == INFO_SIZE) ? INFO_NONE : INFO_SIZE;
      force_redraw = true;
      break;
    case KEY_UP:
      if (selected)
        selected--;
      break;
    case KEY_DOWN:
      if (selected + 1 < entries.size())
        selected++;
      break;
    case KEY_RIGHT:
      enter();
      break;
    case KEY_LEFT:
      back();
      break;
    case KEY_ENTER:
      open();
      break;
    }
  }
}

int main() {
  enableRaw();
  updateCwd();
  load();
  clear();

  std::thread worker(sizeWorkerThread);

  loop();

  workerRunning = false;
  sizeCv.notify_all();
  worker.join();

  return 0;
}
