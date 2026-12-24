#pragma once
// codex-8e3d, #851. Included after bbeam's HistoryNode and word operations.
// POSIX, one private directory per search. A layer records only new turns.
// Publishing CURRENT after fsync of the layer is the commit point.
#include <cerrno>
#include <cstdio>
#include <filesystem>
#include <fcntl.h>
#include <iomanip>
#include <sstream>
#include <sys/file.h>
#include <sys/stat.h>
#include <unistd.h>

namespace beam_io {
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

struct Progress {
  int minimum, current, fox, peak;
  double elapsed;
};

class Journal {
  int dir = -1;
  int saved = 0;
  string signature;
  uint64_t chain = 0, expected = 0;
  bool linear;

  void marker(int &step, uint64_t &sum, bool save) {
    Block block(dir, "CURRENT", 14695981039346656037ULL, save);
    block.check(int(signature.size()));
    string value = signature;
    block.bytes(value.data(), value.size());
    require(value == signature, "different engine, settings or input");
    block.scalar(step);
    block.scalar(sum);
    block.finish();
  }

  // Inherit the side from the parent and reconstruct the child by exact
  // free-group operations instead of saving every visited word.
  void turn(Block &block, HistoryNode &node, const vector<HistoryNode> &history, bool save) {
    block.scalar(node.parent_idx);
    require(node.parent_idx >= 0 && node.parent_idx < saved, "bad parent");
    const auto &parent = history[node.parent_idx];
    block.scalar(node.rot_or_pos);
    require(node.rot_or_pos >= 0 && size_t(node.rot_or_pos) <= parent.word.size(), "bad cut");
    int n = int(node.s_root.size());
    block.scalar(n);
    require(n > 0 && size_t(n) <= max(size_t(64), parent.word.size()), "bad root length");
    if (!save) node.s_root.resize(n);
    block.bytes(node.s_root.data(), n);
    block.scalar(node.theta_used);
    block.scalar(node.fox_norm);
    block.scalar(node.syl_len);
    block.scalar(node.pbon);
    block.bytes(node.z_cent.data(), node.z_cent.size());
    uint64_t key = save ? wyhash_str(node.word) : 0;
    block.scalar(key);
    if (save) return;
    require(node.theta_used <= (linear ? 0 : 1) &&
            all_of(node.s_root.begin(), node.s_root.end(), [](unsigned char c) { return c < 4; }) &&
            all_of(node.z_cent.begin(), node.z_cent.end(), [](unsigned char c) { return c < 5; }),
            "invalid turn");
    node.side = parent.side;
    string inv = inv_word(node.s_root);
    string fifth = inv + inv + inv + inv + inv;
    const auto &w = parent.word;
    const size_t k = size_t(node.rot_or_pos);
    if (linear) node.word = free_reduce(w.substr(0, k) + fifth + w.substr(k));
    else {
      auto cyc = cyc_reduce(fifth + w.substr(k) + w.substr(0, k));
      node.word = canon_rot(node.theta_used ? theta_word(cyc) : cyc);
    }
    require(wyhash_str(node.word) == key, "turn replay mismatch");
  }

  void layer(int step, vector<HistoryNode> &history, vector<int> &a, vector<int> &b,
             Progress &stats, bool save) {
    Block block(dir, "layer-" + to_string(step), chain, save);
    block.check(step);
    block.check(saved);
    int end = int(history.size());
    block.scalar(end);
    require(end >= saved, "bad history size");
    for (int i = saved; i < end; ++i) {
      if (!save) history.emplace_back(HistoryNode{});
      turn(block, history[i], history, save);
    }
    auto frontier = [&](vector<int> &ids, int side) {
      int n = int(ids.size());
      block.scalar(n);
      require(n >= 0 && n <= end - saved, "bad frontier size");
      if (!save) ids.resize(n);
      for (int &i : ids) {
        block.scalar(i);
        require(i >= saved && i < end && history[i].side == side, "bad frontier index");
      }
    };
    frontier(a, 0);
    frontier(b, 1);
    block.scalar(stats.minimum);
    block.scalar(stats.current);
    block.scalar(stats.fox);
    block.scalar(stats.peak);
    block.scalar(stats.elapsed);
    chain = block.finish();
    saved = end;
  }

public:
  int resumed = 0;
  size_t resumed_visits = 0;
  double previous_seconds = 0;
  Journal(const string &path, bool resume, string settings, const string &telemetry, bool eq,
          int limit, int pause) : signature(std::move(settings)), linear(eq) {
    if (path.empty()) return;
    if (!resume) require(mkdir(path.c_str(), 0700) == 0, "need a fresh directory");
    dir = open(path.c_str(), O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
    require(dir >= 0 && flock(dir, LOCK_EX | LOCK_NB) == 0, "missing or busy directory");
    if (!telemetry.empty()) {
      // A dangling destination symlink can resolve to a future layer
      // or CURRENT only after the next commit. Reject it before writing.
      require(!fs::is_symlink(fs::symlink_status(telemetry)), "telemetry cannot be a symlink");
      auto p = fs::weakly_canonical(fs::absolute(telemetry));
      require(p != fs::canonical(path) && p.parent_path() != fs::canonical(path),
              "telemetry must be outside the directory");
    }
    chain = wyhash_str(signature);
    if (resume) {
      marker(resumed, expected, false);
      require(resumed >= 0 && resumed <= limit && (!pause || pause > resumed), "bad resume step");
      require(resumed || expected == chain, "wrong initial checksum");
    } else marker(resumed, chain, true);
  }
  Journal(const Journal &) = delete;
  ~Journal() { if (dir >= 0) close(dir); }
  bool enabled() const { return dir >= 0; }

  template<class Index>
  void restore(vector<HistoryNode> &history, vector<int> &a, vector<int> &b,
               Progress &stats, Index index) {
    saved = int(history.size());
    for (int step = 1; step <= resumed; ++step) {
      int first = saved;
      layer(step, history, a, b, stats, false);
      index(first, step);
    }
    require(!resumed || expected == chain, "wrong layer chain");
    if (resumed) resumed_visits = history.size();
    previous_seconds = stats.elapsed;
  }
  void commit(int step, vector<HistoryNode> &history, vector<int> &a, vector<int> &b, Progress stats) {
    if (enabled()) {
      require(history.size() <= size_t(numeric_limits<int>::max()), "history limit");
      layer(step, history, a, b, stats, true);
      marker(step, chain, true);
    }
  }
};
}  // namespace beam_io
