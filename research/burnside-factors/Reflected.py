# research/burnside-factors/Reflected.py
"""codex-2127. Free replay for #371 and inputs for the linear calculation."""
import json

from Lines import inv, power, replay
from RusFixed import free
from TwistedOrbit import J, fold
from TwistedPowers import reduced, rho, theta

if not __debug__:
    raise RuntimeError("Enable assertions")


def generation(steps, w):
    loops = steps + [J, reduced(w)]
    # These are explicit conjugates of powers in the original marks.
    for loop in [
        "aaaaa",
        "aabABAbababababaabaBAA",
        "aaBaBaBaBaBA",
        "aabABABaBBabAbABBBBBaBaBAbbAbabaBAA",
        "aabABABaBBabAbAAAAABaBAbbAbabaBAA",
    ]:
        assert any(loop == loop[:j] + loop[j:j+k]*5 + inv(loop[:j])
                   for j in range(len(loop)) for k in (1, 2))
        loops.append(loop)
    deductions, proofs = fold(loops, free_targets="ab")

    def evaluate(indices):
        assert all(1 <= abs(i) <= len(loops) for i in indices)
        return free("".join(power(loops[abs(i)-1], 1 if i > 0 else -1)
                            for i in indices))

    for target, proof in deductions:
        assert evaluate(proof) == free(target)
        loops.append(free(target))
    assert [evaluate(q) for q in proofs] == ["a", "b"]
    assert len(deductions) == 368


def inputs():
    t = "aabAB"
    steps = [t]
    for _ in range(4):
        steps.append(reduced(theta(steps[-1])))
    d0 = inv(t) + theta(t)
    w = rho(theta(d0))
    generation(steps, w)
    # reduced() replays every change by free reduction and fifth powers.
    stabilizers = []
    for u in [d0, t + d0 + inv(t)]:
        for i in range(5):
            u = reduced(u)
            stabilizers.extend([u, reduced(rho(u))])
            if i < 4:
                u = theta(u)
    replay(theta(J), J)
    replay(rho(J), inv(J))
    return dict(stabilizers=stabilizers, target=reduced(t + w + inv(t)))


if __name__ == "__main__":
    print(json.dumps(inputs()))
