#pragma once
// Order-sensitive guidance for linear equality searches (codex-8e3d, #837).
#include <algorithm>
#include <array>
#include <limits>
#include <string_view>
#include <vector>

// For reduced words u and v, |red(u v^-1)| = |u|+|v|-2*lcs(u,v),
// with lcs the longest common suffix. Reading from the other end gives
// |red(u^-1 v)|. Each radix tree stores a shortest word below each node.
// The indexed strings must stay alive and unchanged until the last query.
class FrontierDistance {
  using Word = std::string_view;
  struct Node {
    Word shortest;
    size_t depth;
    std::array<size_t, 4> next{};
  };
  bool suffix;
  std::vector<Node> nodes;

  unsigned letter(Word w, size_t i) const {
    return static_cast<unsigned char>(w[suffix ? w.size() - 1 - i : i]);
  }

public:
  FrontierDistance(bool from_end, Word seed) : suffix(from_end), nodes{{seed, 0}} {
    insert(seed);
  }

  void insert(Word w) {
    size_t cur = 0, pos = 0;
    for (;;) {
      if (w.size() < nodes[cur].shortest.size()) nodes[cur].shortest = w;
      if (pos == w.size()) return;
      const auto c = letter(w, pos);
      size_t child = nodes[cur].next[c];
      if (!child) {
        nodes[cur].next[c] = nodes.size();
        nodes.push_back({w, w.size()});
        return;
      }
      Word old = nodes[child].shortest;
      while (pos < w.size() && pos < nodes[child].depth && letter(old, pos) == letter(w, pos)) ++pos;
      if (pos < nodes[child].depth) {
        // Split a compressed edge, preserving its old subtree.
        nodes[cur].next[c] = nodes.size();
        cur = nodes.size();
        nodes.push_back({old, pos});
        nodes[cur].next[letter(old, pos)] = child;
      } else {
        cur = child;
      }
    }
  }

  size_t distance(Word w) const {
    size_t cur = 0, pos = 0, best = std::numeric_limits<size_t>::max();
    for (;;) {
      // The shortest descendant gives the best length bound for this
      // common segment. Continuing along the matching edge considers
      // every possible longer overlap, including a partial final edge.
      Word v = nodes[cur].shortest;
      while (pos < w.size() && pos < nodes[cur].depth && letter(w, pos) == letter(v, pos)) ++pos;
      best = std::min(best, w.size() + v.size() - 2*pos);
      if (pos == w.size() || pos < nodes[cur].depth) return best;
      cur = nodes[cur].next[letter(w, pos)];
      if (!cur) return best;
    }
  }
};
