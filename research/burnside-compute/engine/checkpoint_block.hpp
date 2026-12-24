#pragma once
// Atomic local journal blocks from codex-8e3d (#851), shared by codex-2f29 (#856).
#include <cerrno>
#include <cstdio>
#include <filesystem>
#include <fcntl.h>
#include <iomanip>
#include <sstream>
#include <sys/file.h>
#include <sys/stat.h>
#include <unistd.h>

namespace checkpoint_io {
namespace fs = std::filesystem;
inline void require(bool ok, const char *what) {
  if (!ok) throw runtime_error(string("checkpoint: ") + what);
}

// Rolling checksum for accidental corruption. A restored proof has the
// same external verification requirement as a fresh one.
class Block {
  int dir;
  string name, temp;
  FILE *fp = nullptr;
  uint64_t hash;
  bool writing;
public:
  Block(int d, const string &file, uint64_t seed, bool save)
      : dir(d), name(file), hash(seed), writing(save) {
    int fd;
    if (save) {
      // A killed process may leave a partial file and its PID can be reused.
      for (uint64_t nonce = 0; ; ++nonce) {
        temp = ".part-" + to_string(getpid()) + "-" + to_string(nonce) + "-" + file;
        fd = openat(dir, temp.c_str(), O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0600);
        if (fd >= 0 || errno != EEXIST) break;
      }
    } else {
      fd = openat(dir, file.c_str(), O_RDONLY | O_NONBLOCK | O_NOFOLLOW | O_CLOEXEC);
    }
    require(fd >= 0, "cannot open block");
    struct stat s{};
    if (!fstat(fd, &s) && S_ISREG(s.st_mode) && s.st_nlink == 1) fp = fdopen(fd, save ? "wb" : "rb");
    if (!fp) {
      close(fd);
      throw runtime_error("checkpoint: expected regular file " + file);
    }
  }
  Block(const Block &) = delete;
  ~Block() {
    if (fp) fclose(fp);
    if (!temp.empty()) unlinkat(dir, temp.c_str(), 0);
  }
  void bytes(void *p, size_t n) {
    require((writing ? fwrite(p, 1, n, fp) : fread(p, 1, n, fp)) == n, "short I/O");
    auto b = static_cast<unsigned char *>(p);
    for (size_t i = 0; i < n; ++i) hash = (hash ^ b[i]) * 1099511628211ULL;
  }
  template<class T> void scalar(T &v) {
    static_assert(is_arithmetic_v<T>);
    bytes(&v, sizeof(v));
  }
  void check(int expected) {
    int actual = expected;
    scalar(actual);
    require(expected == actual, "wrong layer or length");
  }
  uint64_t finish() {
    const uint64_t calculated = hash;
    uint64_t sum = calculated;
    scalar(sum);
    if (!writing) {
      require(sum == calculated && fgetc(fp) == EOF && !ferror(fp), "damaged block");
    } else {
      require(fflush(fp) == 0 && fsync(fileno(fp)) == 0, "cannot sync block");
      FILE *done = fp;
      fp = nullptr;
      require(fclose(done) == 0 && renameat(dir, temp.c_str(), dir, name.c_str()) == 0,
              "cannot publish block");
      temp.clear();
      require(fsync(dir) == 0, "cannot sync directory");
    }
    return sum;
  }
};

}  // namespace checkpoint_io
