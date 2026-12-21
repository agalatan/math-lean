# codex-8e3d · #359. Free replay of the shorter twisted-shift test.
from Lines import inv, power, replay
from RusFixed import free
from TwistedOrbit import J, collect, d, delta, fold, lift, norm, phi

if not __debug__:
    raise RuntimeError("Enable assertions")

def theta(w):
    return free(d + phi(w) + inv(d))

def tau(w):
    return w.translate(str.maketrans("bB", "Bb"))

h = "baBBabb"
p = h + inv(tau(h))

def rho(w):
    return free(p + tau(w) + inv(p))

def central():
    # A shorter certificate for a different test, by expanding a two-letter fold.
    u = ["a"]
    for _ in range(4):
        u.append(reduced(theta(u[-1])))
    seeds = [u[0], u[1], reduced(rho(u[3])), u[4], J]
    for prefix, root in [("", "b"), ("baBBaBABBA", "B"), ("baBBaBA", "aB")]:
        seeds.append(prefix + root*5 + inv(prefix))
    indices = [
        1, -6, -1, -1, 5, 3, 3, -5, -2, -2, 5, -3, -3, -5, 1,
        1, -5, 4, 5, -7, -1, -1, 5, 3, 3, -5, 2, 2, 2, 5,
        -3, -5, 1, 1, 1, -6, -1, -1, 5, 3, 3, -5, -2, -2, 5,
        -3, -3, -5, 1, 1, -5, 4, 5, -7, -8, 7, -5, -4, 5, -1,
        -1, 5, 3, 3, -5, 2, 2, 5, -3, -3, -5, 1, 1, 6,
    ]
    assert len(indices) == 74
    assert free("".join(power(seeds[abs(j)-1], 1 if j > 0 else -1) for j in indices)) == "b"
    print("b from a, theta(a), rho(theta^3(a)), theta^4(a), J and three fifth powers")


def reduced(w):
    s = ""
    for c in w:
        s = free(s+c)
        if s.endswith(c*3):
            s = s[:-3] + inv(c)*2
    replay(s,w)
    return s

def check():
    replay(rho(J), inv(J))
    replay(theta(J), J)
    assert len(J) == 42 and all(J.count(c) == J.count(c.upper()) for c in "ab")
    # The norm supplies the missing power in the four-position check.
    t = "aabAB"
    tests = [power(t,j) for j in (1, -1, 2, -2)]
    seeds = [J]
    for s in tests:
        u = delta(s)
        replay(u, s + inv(theta(s)))
        w = u
        for _ in range(5):
            seeds.extend([w, rho(w)])
            w = theta(w)

    loops = list(map(collect, seeds))
    for w, seed in zip(loops, seeds):
        replay(lift(w), seed)
    steps, proofs = fold(loops)

    # Every deduction is checked without trusting a vertex name or a fold.
    def evaluate(proof):
        assert all(1 <= abs(k) <= len(loops) for k in proof)
        return free("".join(power(loops[abs(k)-1], 1 if k > 0 else -1) for k in proof))

    counts = [0]*5
    for step in steps:
        if len(step) == 2:
            target, proof = step
            assert evaluate(proof) == free(target)
            loops.append(free(target))
        else:
            path, t, k = step
            counts[k] += 1
            w = norm(t,k)
            replay(lift(w), (lift(t) + power("a",-k))*5)
            loops.append(path + w + inv(path))
    assert len(proofs) == 5
    for c, proof in zip("bcdef", proofs):
        assert evaluate(proof) == c
    assert len(steps) == 1443 and counts == [10, 9, 0, 0, 10]
    print("Three tests plus one by the norm,", len(steps), "steps, norms by stride", counts)
    central()

if __name__ == "__main__":
    check()
