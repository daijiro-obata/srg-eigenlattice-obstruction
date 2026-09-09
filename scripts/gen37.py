# -*- coding: utf-8 -*-
"""37 インスタンスを 630/169 のテンプレートどおりに生成する。"""
import json, sys

def nest(parts):
    if len(parts) == 1: return str(parts[0])
    s = str(parts[-1])
    for p in reversed(parts[:-1]): s = "%d * (%s)" % (p, s)
    return s

def flat(fac):
    parts = []
    for p, e in sorted((int(p), e) for p, e in fac.items()): parts += [p]*e
    return parts

def factor(n):
    parts, d = [], 2
    while d*d <= n:
        while n % d == 0: parts.append(d); n //= d
        d += 1
    if n > 1: parts.append(n)
    return parts

def L(n): return "(%d)" % n if n < 0 else str(n)

def chain(kind, n, parts):
    """primeFactors / factorization の rw 連鎖"""
    dist = sorted(set(parts))
    mul  = "Nat.%s_mul (by norm_num) (by norm_num)" % kind
    prm  = "Nat.Prime.%s (by norm_num)" % kind
    items = [mul]*(len(parts)-1) + [prm]*len(dist)
    return items

def emit(d):
    v, k, l, m = d["params"]                       # 実際に定理を立てるパラメータ
    ov, ok, ol, om = d["orig"]                     # Brouwer 表の原グラフ側
    r, s, f, g = d["r"], d["s"], d["f"], d["g"]
    c1 = d["c1"]; c1abs = abs(c1); S = d["S"]; half = d["half"]
    P = d["P"]
    cparts = flat(d["fac_c1"]); cdist = sorted(set(cparts))
    vparts = factor(v); vdist = sorted(set(vparts))
    (q, qa) = [(int(x), e) for x, e in d["fac_rs"].items()][0]
    ident = "no_srglike_%d_%d_%d_%d" % (v, k, l, m)

    note = ""
    if d["use_compl"]:
        note = "\n    Brouwer table: complement of (%d,%d,%d,%d)." % (ov, ok, ol, om)
    if d["symbol"] == "-":
        note += "\n    KNOWN nonexistent -- independent re-derivation."

    out = []
    A = out.append
    A("/-- ({v},{k},{l},{m}){note}\n    r = {r}, s = {s}, f = {f}, g = {g}, c1 = {c1} = {sg}{cf},"
      "\n    |r-s| = {q}^{qa} with {q} = 1 mod 4,  branchS {c1abs} {v} = {S},  f/2 = {half}. -/"
      .format(v=v,k=k,l=l,m=m,note=note,r=r,s=s,f=f,g=g,c1=c1,
              sg="-" if c1<0 else "", cf=nest(cparts), q=q, qa=qa, c1abs=c1abs, S=S, half=half))
    A("theorem %s (A : Matrix (Fin %d) (Fin %d) ℤ)" % (ident, v, v))
    A("    (h : SRGLike %d %d %d %d A) : False := by" % (v, k, l, m))
    A("  refine branchD_core h %s %s %d %d (by norm_num) (by norm_num) (by norm_num)"
      % (L(r), L(s), f, g))
    A("    (by norm_num) (by norm_num) ⟨%s, by norm_num⟩ ⟨%s, by norm_num⟩ (by norm_num)"
      % (L((r-1)//2), L((c1-1)//2)))
    A("    (by norm_num) (by norm_num) ?_ ?_")
    A("  · -- (P8): |r - s| = %d^%d and %d ≡ 1 (mod 4)" % (q, qa, q))
    A("    exact hp3_of_rs (no3_dvd_of_primePow (q := %d) (a := %d)" % (q, qa))
    A("      (by norm_num) (by norm_num) (by norm_num))")
    A("  · -- branchS %d %d = %d,  f/2 = %d" % (c1abs, v, S, half))
    A("    have hnorm : ((%s - %d) * (%s - %s) : ℤ).natAbs = %d := by norm_num"
      % (L(r), k, L(r), L(s), c1abs))
    A("    rw [hnorm]")
    # primeFactors
    A("    have hpf : (%d : ℕ).primeFactors = {%s} := by" % (c1abs, ", ".join(map(str, cdist))))
    A("      have hc : (%d : ℕ) = %s := by norm_num" % (c1abs, nest(cparts)))
    items = chain("primeFactors", c1abs, cparts)
    A("      rw [hc, " + ",\n        ".join(items) + "]")
    A("      decide")
    A("    have hfilter : (({%s} : Finset ℕ).filter (fun p => p %% 4 = 3)) = %s := by decide"
      % (", ".join(map(str, cdist)), ("{" + ", ".join(map(str, P)) + "}") if P else "∅"))
    if P:
        A("    have hv : (%d : ℕ) = %s := by norm_num" % (v, nest(vparts)))
        fs = ["Finsupp.single %d 1" % p for p in vparts]
        rhs = fs[-1]
        for t in reversed(fs[:-1]): rhs = "%s + (%s)" % (t, rhs)
        A("    have hfact : (%d : ℕ).factorization = %s := by" % (v, rhs))
        items = chain("factorization", v, vparts)
        A("      rw [hv, " + ",\n        ".join(items) + "]")
        vp = dict((int(p), e) for p, e in d["vp_v"].items())
        for p in P:
            A("    have hf%d : (%d : ℕ).factorization %d = %d := by" % (p, v, p, vp[p]))
            A("      rw [hfact]")
            A("      simp [Finsupp.add_apply, Finsupp.single_apply]")
    A("    have hS : branchS %d %d = %d := by" % (c1abs, v, S))
    A("      unfold branchS")
    if not P:
        A("      rw [hpf, hfilter, Finset.sum_empty]")
    elif len(P) == 1:
        A("      rw [hpf, hfilter, Finset.sum_singleton, hf%d]" % P[0])
    else:
        A("      rw [hpf, hfilter]")
        A("      rw [show ({%s} : Finset ℕ) = insert %d {%s} from rfl,"
          % (", ".join(map(str, P)), P[0], ", ".join(map(str, P[1:]))))
        A("        " + "Finset.sum_insert (by decide), "*(len(P)-1)
          + "Finset.sum_singleton,")
        A("        " + ", ".join("hf%d" % p for p in P) + "]")
    A("      try norm_num")
    A("    rw [hS, show (%d / 2 : ℕ) = %d from by norm_num]" % (f, half))
    A("    intro hcontra")
    if half % 2 == 0:
        A("    have hh : ((-1 : ZMod 4)) ^ %d = 1 := by" % half)
        A("      rw [show (%d : ℕ) = 2 * %d from by norm_num, pow_mul," % (half, half//2))
        A("        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow]")
    else:
        A("    have hh : ((-1 : ZMod 4)) ^ %d = -1 := by" % half)
        A("      rw [show (%d : ℕ) = 2 * %d + 1 from by norm_num, pow_succ, pow_mul," % (half, half//2))
        A("        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow, one_mul]")
    A("    rw [hh] at hcontra")
    A("    exact absurd hcontra (by decide)")
    return "\n".join(out)

data = json.load(open(sys.argv[1] if len(sys.argv) > 1 else "data/inst_data.json"))
print("""/-
Instances of `branchD_core`: all parameter sets in Brouwer's table (v ≤ 1300)
ruled out by the mod-4 discriminant obstruction.

  35 unresolved parameter sets
+  2 independent re-derivations of known nonexistence

GENERATED -- do not edit by hand.
-/
import SRG_Main
import SRG_InstanceLemmas
import Mathlib.Tactic.NormNum.Prime

open Matrix

namespace SRGObstruction
""")
for d in data:
    print()
    print(emit(d))
print("\nend SRGObstruction")
