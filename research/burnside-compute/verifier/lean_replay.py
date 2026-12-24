#!/usr/bin/env python3
"""Emit a kernel-checkable Lean replay for an ordinary word certificate.

codex-1e9f, #853. The emitted source must still be checked by Lean.
"""
import argparse
import io
from pathlib import Path
import subprocess
import sys

import export_product as ep
import verify_cert as vc
from verify_cert import free_red as red, inv_word as inv


def extract(text, *, target=None, target_b=None, lhs=None, rhs=None,
            c5_target=None, max_root_len=0):
    """Return x,y,t,rs with x = product(r^5 for r in rs) t y t^-1 in F(a,b)."""
    opts = {"target": target, "target-b": target_b, "lhs": lhs, "rhs": rhs,
            "c5-target": c5_target, "max-root-len": max_root_len}
    # Join each option with = so malformed words cannot become flags.
    cmd = [sys.executable, "-O", str(Path(vc.__file__))]
    cmd += [f"--{k}={v}" for k, v in opts.items() if v is not None]
    result = subprocess.run(cmd, input=text, capture_output=True, text=True)
    if result.returncode:
        raise ValueError(result.stderr.strip())
    mode, aut, _, sections = vc.parse_stream(io.StringIO(text, newline=None))

    def arm(word, key):
        if mode != "BIDIR_EQ":
            return ep.path(word, sections[key]["cyc_turns"])
        sec = sections[key]
        _, mid, changes, _ = vc.replay_linear_chain(sec["start"], sec["lin_turns"])
        return [ep.conjugate(h, inv(r)) for h, r in changes], "", mid

    x = c5_target if mode == "C5BFS" else lhs if mode == "BIDIR_EQ" else target
    x = ep.spell(x) if mode == "C5BFS" and set(x) <= set("1234") else vc.normalize_cli_word(x, "left")
    y = t = ""
    if mode in ("BIDIR_EQ", "BIDIR_CONJ"):
        eq = mode == "BIDIR_EQ"
        y = vc.normalize_cli_word(rhs if eq else target_b, "right")
        rs, u, e = arm(x, "PATH LHS" if eq else "PATH A")
        ss, v, d = arm(y, "PATH RHS" if eq else "PATH B")
        if e != d:
            raise ValueError("distinct endpoints")
        # x = R u E u^-1 and y = S v E v^-1. Hence x (t y t^-1)^-1 = R t S^-1 t^-1.
        t = red(u + inv(v))
        roots = rs + [ep.conjugate(t, r) for r in ep.inverse_product(ss)]
    elif mode == "COLLAPSE":
        roots, _, _ = arm(x, "DEFAULT")
    elif mode == "MIRROR":
        roots = ep.mirror_product(red(x), aut, arm(x, "PATH 1"), arm(x, "PATH 2"))
    elif mode == "C5BFS":
        sec = sections["DEFAULT"]
        roots = ep.lift_c5(red(x), sec["c5_start"][1], sec["c5_turns"])
    else:
        raise ValueError("unsupported certificate mode")
    roots = [r for r in roots if r]
    ep.check_product(red(x + t + inv(y) + inv(t)), roots)
    return x, y, t, roots


def compress(roots):
    """Write each root as h c h^-1. Store the reduced gap from the previous h."""
    previous = ""
    for r in roots:
        k = 0
        while k < len(r)//2 and r[k] == r[-1-k].swapcase():
            k += 1
        h = r[:k]
        yield red(inv(previous) + h), r[k:len(r)-k]
        previous = h
    yield inv(previous), ""


def letters(word):
    if not set(word) <= set("abAB"):
        raise ValueError("invalid letter")
    if len(word) > 80:
        parts = [letters(word[i:i+80]) for i in range(0, len(word), 80)]
        return "(List.flatten [" + ",\n   ".join(parts) + "])"
    return "[" + ",".join(word) + "]"


def source(x, y, t, roots):
    """Only letter lists and their checked spellings depend on the input."""
    base = Path(__file__).resolve().parents[2] / "burnside-5/Burnside5/Tools/J1Ten.lean"
    out = [base.read_text(encoding="utf-8"), """
namespace CampaignReplay
open Burnside5.J1TenCertificate
open Letter
set_option maxHeartbeats 0
set_option maxRecDepth 32768
"""]
    for name, w in [("lhsWord", x), ("rhsWord", y), ("witnessWord", t)]:
        out.append(f"def {name} : Word := {letters(w)}")
        out.append(f'theorem {name}_spelling : {name}.map encode = "{w}".toList := by decide +kernel')
    pairs = [f"({letters(gap)}, {letters(c)})" for gap, c in compress(roots)]
    out.append("def steps : List (Word × Word) := [\n  " + ",\n  ".join(pairs) + "]")
    out.append(PROOF)
    return "\n".join(out)


PROOF = """
def based : Word := witnessWord ++ rhsWord ++ witnessWord.reverse.map inverse

def replay (ps : List (Word × Word)) (s : Word) : Word :=
  ps.foldr (fun p t ↦ run p.1 (five p.2 t)) s

def erase (ps : List (Word × Word)) := ps.map (fun p ↦ (p.1, ([] : Word)))

theorem checked : replay steps (run based []) = run lhsWord [] := by decide +kernel
theorem gaps : replay (erase steps) [] = [] := by decide +kernel

variable {G : Type*} [Group G] (x y : G)

theorem eval_reverse (w : Word) :
    eval x y (w.reverse.map inverse) = (eval x y w)⁻¹ := by
  induction w with
  | nil => simp [eval]
  | cons l w ih =>
    rw [List.reverse_cons, List.map_append, eval_cons, mul_inv_rev, ← ih]
    have hi : val x y (inverse l) = (val x y l)⁻¹ := by cases l <;> simp [val, inverse]
    simp [eval, hi]

def mixed (ps : List (Word × Word)) :=
  (ps.map (fun p ↦ eval x y p.1 * eval x y p.2 ^ 5)).prod

theorem eval_replay (ps : List (Word × Word)) (s : Word) :
    eval x y (replay ps s) = mixed x y ps * eval x y s := by
  induction ps with
  | nil => simp [replay, mixed]
  | cons p ps ih =>
    change eval x y (run p.1 (five p.2 (replay ps s))) = _
    rw [eval_run, eval_five, ih]
    simp only [mixed, List.map_cons, List.prod_cons, mul_assoc]

theorem literal :
    eval x y lhsWord = mixed x y steps *
      (eval x y witnessWord * eval x y rhsWord * (eval x y witnessWord)⁻¹) := by
  have h := congrArg (eval x y) checked
  rw [eval_replay, eval_run, eval_run, eval_nil, mul_one, mul_one] at h
  have hb : eval x y based =
      eval x y witnessWord * eval x y rhsWord * (eval x y witnessWord)⁻¹ := by
    rw [← eval_reverse]
    simp only [based, eval, List.map_append, List.prod_append, mul_assoc]
  rw [hb] at h
  exact h.symm

theorem exponentFive (law : ∀ g : G, g ^ 5 = 1) :
    eval x y lhsWord = eval x y witnessWord * eval x y rhsWord * (eval x y witnessWord)⁻¹ := by
  have h := congrArg (eval x y) gaps
  rw [eval_replay, eval_nil, mul_one] at h
  have he : mixed x y steps = mixed x y (erase steps) := by
    simp only [mixed, erase, List.map_map, Function.comp_def, law]
  rw [literal, he, h, one_mul]

#print axioms literal
#print axioms exponentFive
end CampaignReplay
"""


def powered_source(x, y, t, roots, base):
    """Prove x = 1 directly when the verified right endpoint is literally base^5."""
    if not base or any(c not in "abAB" for c in base) or y != base * 5:
        raise ValueError("--fifth-base requires an exact nonempty fifth power on the right")
    # Absorb t y t^-1 as one more fifth. The final conjugator gap now
    # telescopes with the preceding one during compression.
    # A nonempty spelling such as aA can represent the identity.
    # Omit its empty conjugate, keeping check_product strict for every factor.
    last = ep.conjugate(t, base)
    factors = roots + [last] if last else roots
    ep.check_product(red(x), factors)
    return source(x, "", "", factors) + """
namespace CampaignReplay
open Burnside5.J1TenCertificate
theorem powered (G : Type*) [Group G] (x y : G) (law : ∀ g : G, g ^ 5 = 1) :
    eval x y lhsWord = 1 := by
  simpa only [rhsWord, witnessWord, eval_nil, inv_one, mul_one] using exponentFive x y law
#print axioms powered
end CampaignReplay
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("target", "target-b", "lhs", "rhs", "c5-target"):
        parser.add_argument("--"+name, action=vc._UniqueOptionAction)
    parser.add_argument("--max-root-len", type=int, default=0, action=vc._UniqueOptionAction)
    parser.add_argument("--fifth-base", action=vc._UniqueOptionAction,
                        help="prove the left word is one when the right word is this base repeated five times")
    parser.add_argument("certificate", type=Path)
    args = vars(parser.parse_args())
    path = args.pop("certificate")
    base = args.pop("fifth_base", None)
    args.pop("_seen_opts", None)
    try:
        proof = extract(path.read_text(encoding="utf-8"), **args)
        print(source(*proof) if base is None else powered_source(*proof, base))
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
