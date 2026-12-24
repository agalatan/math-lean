#pragma once
// codex-8e3d, #861. On slots 13..22 all light moves split into
//   {13,14,16,17}, {19,20,21,22}, {15}, {18}.
// Each 4-block has the four unit axes plus one diagonal (up to sign).
// The two scalar blocks have only unit steps. Check against every actual
// brick in test_bbeam_core. An optional 13-digit prefix also guides the
// other light slots. This weighted score is not a move-count bound.
#include "central33.hpp"

namespace light_meet {
using central33::ZVec;
using Four = std::array<int, 4>;
constexpr Four first{13, 14, 16, 17}, last{19, 20, 21, 22};

inline int lee(int v) {
  v = (v + 10) % 5;  // v in [-8,8]
  return std::min(v, 5-v);
}

inline int pack(const ZVec &z, const Four &slots) {
  int k = 0;
  for (int i : slots) k = 5*k + z[i];
  return k;
}

class Guide {
  struct Tables {
    std::array<uint8_t, 625> a{}, b{};
    std::array<uint8_t, 5> x{}, y{};
    ZVec target{};

    void init(const ZVec &goal) {
      target = goal;
      auto block = [&](auto &table, Four slots, Four diag) {
        for (int i = 0; i < 625; ++i) {
          // Minimize over signed uses of the diagonal modulo five.
          int best = 100;
          for (int d = 0; d < 5; ++d) {
            int cost = lee(d), t = i;
            for (int j = 3; j >= 0; --j, t /= 5)
              cost += lee(t%5 - goal[slots[j]] - d*diag[j]);
            best = std::min(best, cost);
          }
          table[i] = uint8_t(best);
        }
      };
      block(a, first, {1,1,1,1});
      block(b, last, {1,-1,1,-1});
      for (int i = 0; i < 5; ++i) {
        x[i] = uint8_t(lee(i-goal[15]));
        y[i] = uint8_t(lee(i-goal[18]));
      }
    }
  };
  Tables targets[2];
  bool folded = false;
  bool full = false;

public:
  void init(const ZVec &goal, const central33::CentralCollector &c33, bool fold, bool all = false) {
    folded = fold;
    full = all;
    targets[0].init(goal);
    if (folded) targets[1].init(c33.step_z(goal, ZVec{}, true));
  }
  int measure(const ZVec &z) const {
    int a = pack(z, first), b = pack(z, last);
    auto cost = [&](const Tables &t) {
      int high = t.a[a] + t.b[b] + t.x[z[15]] + t.y[z[18]];
      if (!full) return high;
      int low = 0;
      for (int i = 0; i < 13; ++i) low += lee(z[i] - t.target[i]);
      return 64 * high + 10 * low;
    };
    return folded ? std::min(cost(targets[0]), cost(targets[1])) : cost(targets[0]);
  }
  int penalty(const ZVec &z) const { return (full ? 1 : 32) * measure(z); }
};
}  // namespace light_meet
