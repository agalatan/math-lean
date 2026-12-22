# codex-8e3d, #373
"""Replay the three generators and two single-sign generation claims."""
from pathlib import Path
from TwistedPowers import J, free, inv, power, reduced, rho, theta, fold

if not __debug__:
    raise RuntimeError("Enable assertions")


def generation(steps, v, extras):
    # The only extra loops used are displayed conjugates of fifth powers.
    words = steps + [J, reduced(v)]
    words.extend(g + q*5 + inv(g) for g, q in extras)
    merges, results = fold(words, free_targets="ab")

    def evaluate(indices):
        assert all(1 <= abs(k) <= len(words) for k in indices)
        return free("".join(power(words[abs(k)-1], 1 if k > 0 else -1)
                            for k in indices))

    for target, proof in merges:
        assert evaluate(proof) == free(target)
        words.append(free(target))
    assert list(map(evaluate, results)) == ["a", "b"]
    print(len(extras), "power loops,", len(merges), "products, both marks recovered")


def check():
    t = "aabAB"
    u = reduced(theta(t))
    r = reduced(theta(theta(rho(t))))
    assert u == "aabABABaBBabbaBAA" and r == "ababaBAA"
    assert free(inv(t) + r + u + t) == "baBBBab"
    assert free("bab" + r + t) == "bababa"
    print("Three generators checked")

    steps = [t]
    for _ in range(4):
        steps.append(reduced(theta(steps[-1])))
    p = free(t + inv(theta(t)))
    m = free(inv(t) + theta(t))
    w = rho(theta(m))
    q = reduced(t + w + inv(t))
    assert p == "aabABaabABBAbbAbabaBAA" and m == "ABaBBabbaBAA"
    assert q == "aaBaBABBAbaaBAbABAbaBaabABBABaBabAABabbabAbAA"
    source = Path(__file__).with_name("EdgePowers.cpp").read_text()
    for s in (J, p, m, q):
        assert '"' + s + '"' in source
    generation(steps, rho(p), [
        ("", "a"), ("AbA", "b"), ("", "b"), ("aa", "b"),
        ("AB", "aBB"), ("ABa", "b"), ("ABaBB", "abb"), ("Ab", "ABab")
    ])
    generation(steps, w, [
        ("", "a"), ("aabABABaBBabAbA", "B"), ("a", "aB"),
        ("aabABA", "ba"), ("aabABABaBBabAbA", "A")
    ])


if __name__ == "__main__":
    check()
