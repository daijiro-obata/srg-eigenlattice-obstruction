/-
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


/-- (154,102,71,60)
    Brouwer table: complement of (154,51,8,21).
    KNOWN nonexistent -- independent re-derivation.
    r = -3, s = 14, f = 132, g = 21, c1 = 1785 = 3 * (5 * (7 * (17))),
    |r-s| = 17^1 with 17 = 1 mod 4,  branchS 1785 154 = 1,  f/2 = 66. -/
theorem no_srglike_154_102_71_60 (A : Matrix (Fin 154) (Fin 154) ℤ)
    (h : SRGLike 154 102 71 60 A) : False := by
  refine branchD_core h (-3) 14 132 21 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨(-2), by norm_num⟩ ⟨892, by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 17^1 and 17 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 17) (a := 1)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 1785 154 = 1,  f/2 = 66
    have hnorm : (((-3) - 102) * ((-3) - 14) : ℤ).natAbs = 1785 := by norm_num
    rw [hnorm]
    have hpf : (1785 : ℕ).primeFactors = {3, 5, 7, 17} := by
      have hc : (1785 : ℕ) = 3 * (5 * (7 * (17))) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({3, 5, 7, 17} : Finset ℕ).filter (fun p => p % 4 = 3)) = {3, 7} := by decide
    have hv : (154 : ℕ) = 2 * (7 * (11)) := by norm_num
    have hfact : (154 : ℕ).factorization = Finsupp.single 2 1 + (Finsupp.single 7 1 + (Finsupp.single 11 1)) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf3 : (154 : ℕ).factorization 3 = 0 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hf7 : (154 : ℕ).factorization 7 = 1 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 1785 154 = 1 := by
      unfold branchS
      rw [hpf, hfilter]
      rw [show ({3, 7} : Finset ℕ) = insert 3 {7} from rfl,
        Finset.sum_insert (by decide), Finset.sum_singleton,
        hf3, hf7]
      try norm_num
    rw [hS, show (132 / 2 : ℕ) = 66 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 66 = 1 := by
      rw [show (66 : ℕ) = 2 * 33 from by norm_num, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (169,42,5,12)
    r = 3, s = -10, f = 126, g = 42, c1 = -507 = -3 * (13 * (13)),
    |r-s| = 13^1 with 13 = 1 mod 4,  branchS 507 169 = 0,  f/2 = 63. -/
theorem no_srglike_169_42_5_12 (A : Matrix (Fin 169) (Fin 169) ℤ)
    (h : SRGLike 169 42 5 12 A) : False := by
  refine branchD_core h 3 (-10) 126 42 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨1, by norm_num⟩ ⟨(-254), by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 13^1 and 13 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 13) (a := 1)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 507 169 = 0,  f/2 = 63
    have hnorm : ((3 - 42) * (3 - (-10)) : ℤ).natAbs = 507 := by norm_num
    rw [hnorm]
    have hpf : (507 : ℕ).primeFactors = {3, 13} := by
      have hc : (507 : ℕ) = 3 * (13 * (13)) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({3, 13} : Finset ℕ).filter (fun p => p % 4 = 3)) = {3} := by decide
    have hv : (169 : ℕ) = 13 * (13) := by norm_num
    have hfact : (169 : ℕ).factorization = Finsupp.single 13 1 + (Finsupp.single 13 1) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf3 : (169 : ℕ).factorization 3 = 0 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 507 169 = 0 := by
      unfold branchS
      rw [hpf, hfilter, Finset.sum_singleton, hf3]
      try norm_num
    rw [hS, show (126 / 2 : ℕ) = 63 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 63 = -1 := by
      rw [show (63 : ℕ) = 2 * 31 + 1 from by norm_num, pow_succ, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow, one_mul]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (169,70,27,30)
    r = 5, s = -8, f = 98, g = 70, c1 = -845 = -5 * (13 * (13)),
    |r-s| = 13^1 with 13 = 1 mod 4,  branchS 845 169 = 0,  f/2 = 49. -/
theorem no_srglike_169_70_27_30 (A : Matrix (Fin 169) (Fin 169) ℤ)
    (h : SRGLike 169 70 27 30 A) : False := by
  refine branchD_core h 5 (-8) 98 70 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨2, by norm_num⟩ ⟨(-423), by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 13^1 and 13 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 13) (a := 1)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 845 169 = 0,  f/2 = 49
    have hnorm : ((5 - 70) * (5 - (-8)) : ℤ).natAbs = 845 := by norm_num
    rw [hnorm]
    have hpf : (845 : ℕ).primeFactors = {5, 13} := by
      have hc : (845 : ℕ) = 5 * (13 * (13)) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({5, 13} : Finset ℕ).filter (fun p => p % 4 = 3)) = ∅ := by decide
    have hS : branchS 845 169 = 0 := by
      unfold branchS
      rw [hpf, hfilter, Finset.sum_empty]
      try norm_num
    rw [hS, show (98 / 2 : ℕ) = 49 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 49 = -1 := by
      rw [show (49 : ℕ) = 2 * 24 + 1 from by norm_num, pow_succ, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow, one_mul]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (209,52,15,12)
    r = -5, s = 8, f = 132, g = 76, c1 = 741 = 3 * (13 * (19)),
    |r-s| = 13^1 with 13 = 1 mod 4,  branchS 741 209 = 1,  f/2 = 66. -/
theorem no_srglike_209_52_15_12 (A : Matrix (Fin 209) (Fin 209) ℤ)
    (h : SRGLike 209 52 15 12 A) : False := by
  refine branchD_core h (-5) 8 132 76 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨(-3), by norm_num⟩ ⟨370, by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 13^1 and 13 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 13) (a := 1)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 741 209 = 1,  f/2 = 66
    have hnorm : (((-5) - 52) * ((-5) - 8) : ℤ).natAbs = 741 := by norm_num
    rw [hnorm]
    have hpf : (741 : ℕ).primeFactors = {3, 13, 19} := by
      have hc : (741 : ℕ) = 3 * (13 * (19)) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({3, 13, 19} : Finset ℕ).filter (fun p => p % 4 = 3)) = {3, 19} := by decide
    have hv : (209 : ℕ) = 11 * (19) := by norm_num
    have hfact : (209 : ℕ).factorization = Finsupp.single 11 1 + (Finsupp.single 19 1) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf3 : (209 : ℕ).factorization 3 = 0 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hf19 : (209 : ℕ).factorization 19 = 1 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 741 209 = 1 := by
      unfold branchS
      rw [hpf, hfilter]
      rw [show ({3, 19} : Finset ℕ) = insert 3 {19} from rfl,
        Finset.sum_insert (by decide), Finset.sum_singleton,
        hf3, hf19]
      try norm_num
    rw [hS, show (132 / 2 : ℕ) = 66 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 66 = 1 := by
      rw [show (66 : ℕ) = 2 * 33 from by norm_num, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (235,52,9,12)
    r = 5, s = -8, f = 140, g = 94, c1 = -611 = -13 * (47),
    |r-s| = 13^1 with 13 = 1 mod 4,  branchS 611 235 = 1,  f/2 = 70. -/
theorem no_srglike_235_52_9_12 (A : Matrix (Fin 235) (Fin 235) ℤ)
    (h : SRGLike 235 52 9 12 A) : False := by
  refine branchD_core h 5 (-8) 140 94 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨2, by norm_num⟩ ⟨(-306), by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 13^1 and 13 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 13) (a := 1)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 611 235 = 1,  f/2 = 70
    have hnorm : ((5 - 52) * (5 - (-8)) : ℤ).natAbs = 611 := by norm_num
    rw [hnorm]
    have hpf : (611 : ℕ).primeFactors = {13, 47} := by
      have hc : (611 : ℕ) = 13 * (47) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({13, 47} : Finset ℕ).filter (fun p => p % 4 = 3)) = {47} := by decide
    have hv : (235 : ℕ) = 5 * (47) := by norm_num
    have hfact : (235 : ℕ).factorization = Finsupp.single 5 1 + (Finsupp.single 47 1) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf47 : (235 : ℕ).factorization 47 = 1 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 611 235 = 1 := by
      unfold branchS
      rw [hpf, hfilter, Finset.sum_singleton, hf47]
      try norm_num
    rw [hS, show (140 / 2 : ℕ) = 70 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 70 = 1 := by
      rw [show (70 : ℕ) = 2 * 35 from by norm_num, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (289,54,1,12)
    KNOWN nonexistent -- independent re-derivation.
    r = 3, s = -14, f = 234, g = 54, c1 = -867 = -3 * (17 * (17)),
    |r-s| = 17^1 with 17 = 1 mod 4,  branchS 867 289 = 0,  f/2 = 117. -/
theorem no_srglike_289_54_1_12 (A : Matrix (Fin 289) (Fin 289) ℤ)
    (h : SRGLike 289 54 1 12 A) : False := by
  refine branchD_core h 3 (-14) 234 54 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨1, by norm_num⟩ ⟨(-434), by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 17^1 and 17 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 17) (a := 1)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 867 289 = 0,  f/2 = 117
    have hnorm : ((3 - 54) * (3 - (-14)) : ℤ).natAbs = 867 := by norm_num
    rw [hnorm]
    have hpf : (867 : ℕ).primeFactors = {3, 17} := by
      have hc : (867 : ℕ) = 3 * (17 * (17)) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({3, 17} : Finset ℕ).filter (fun p => p % 4 = 3)) = {3} := by decide
    have hv : (289 : ℕ) = 17 * (17) := by norm_num
    have hfact : (289 : ℕ).factorization = Finsupp.single 17 1 + (Finsupp.single 17 1) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf3 : (289 : ℕ).factorization 3 = 0 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 867 289 = 0 := by
      unfold branchS
      rw [hpf, hfilter, Finset.sum_singleton, hf3]
      try norm_num
    rw [hS, show (234 / 2 : ℕ) = 117 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 117 = -1 := by
      rw [show (117 : ℕ) = 2 * 58 + 1 from by norm_num, pow_succ, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow, one_mul]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (289,90,23,30)
    r = 5, s = -12, f = 198, g = 90, c1 = -1445 = -5 * (17 * (17)),
    |r-s| = 17^1 with 17 = 1 mod 4,  branchS 1445 289 = 0,  f/2 = 99. -/
theorem no_srglike_289_90_23_30 (A : Matrix (Fin 289) (Fin 289) ℤ)
    (h : SRGLike 289 90 23 30 A) : False := by
  refine branchD_core h 5 (-12) 198 90 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨2, by norm_num⟩ ⟨(-723), by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 17^1 and 17 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 17) (a := 1)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 1445 289 = 0,  f/2 = 99
    have hnorm : ((5 - 90) * (5 - (-12)) : ℤ).natAbs = 1445 := by norm_num
    rw [hnorm]
    have hpf : (1445 : ℕ).primeFactors = {5, 17} := by
      have hc : (1445 : ℕ) = 5 * (17 * (17)) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({5, 17} : Finset ℕ).filter (fun p => p % 4 = 3)) = ∅ := by decide
    have hS : branchS 1445 289 = 0 := by
      unfold branchS
      rw [hpf, hfilter, Finset.sum_empty]
      try norm_num
    rw [hS, show (198 / 2 : ℕ) = 99 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 99 = -1 := by
      rw [show (99 : ℕ) = 2 * 49 + 1 from by norm_num, pow_succ, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow, one_mul]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (289,126,53,56)
    r = 7, s = -10, f = 162, g = 126, c1 = -2023 = -7 * (17 * (17)),
    |r-s| = 17^1 with 17 = 1 mod 4,  branchS 2023 289 = 0,  f/2 = 81. -/
theorem no_srglike_289_126_53_56 (A : Matrix (Fin 289) (Fin 289) ℤ)
    (h : SRGLike 289 126 53 56 A) : False := by
  refine branchD_core h 7 (-10) 162 126 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨3, by norm_num⟩ ⟨(-1012), by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 17^1 and 17 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 17) (a := 1)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 2023 289 = 0,  f/2 = 81
    have hnorm : ((7 - 126) * (7 - (-10)) : ℤ).natAbs = 2023 := by norm_num
    rw [hnorm]
    have hpf : (2023 : ℕ).primeFactors = {7, 17} := by
      have hc : (2023 : ℕ) = 7 * (17 * (17)) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({7, 17} : Finset ℕ).filter (fun p => p % 4 = 3)) = {7} := by decide
    have hv : (289 : ℕ) = 17 * (17) := by norm_num
    have hfact : (289 : ℕ).factorization = Finsupp.single 17 1 + (Finsupp.single 17 1) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf7 : (289 : ℕ).factorization 7 = 0 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 2023 289 = 0 := by
      unfold branchS
      rw [hpf, hfilter, Finset.sum_singleton, hf7]
      try norm_num
    rw [hS, show (162 / 2 : ℕ) = 81 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 81 = -1 := by
      rw [show (81 : ℕ) = 2 * 40 + 1 from by norm_num, pow_succ, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow, one_mul]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (375,154,53,70)
    r = -21, s = 4, f = 66, g = 308, c1 = 4375 = 5 * (5 * (5 * (5 * (7)))),
    |r-s| = 5^2 with 5 = 1 mod 4,  branchS 4375 375 = 0,  f/2 = 33. -/
theorem no_srglike_375_154_53_70 (A : Matrix (Fin 375) (Fin 375) ℤ)
    (h : SRGLike 375 154 53 70 A) : False := by
  refine branchD_core h (-21) 4 66 308 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨(-11), by norm_num⟩ ⟨2187, by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 5^2 and 5 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 5) (a := 2)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 4375 375 = 0,  f/2 = 33
    have hnorm : (((-21) - 154) * ((-21) - 4) : ℤ).natAbs = 4375 := by norm_num
    rw [hnorm]
    have hpf : (4375 : ℕ).primeFactors = {5, 7} := by
      have hc : (4375 : ℕ) = 5 * (5 * (5 * (5 * (7)))) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({5, 7} : Finset ℕ).filter (fun p => p % 4 = 3)) = {7} := by decide
    have hv : (375 : ℕ) = 3 * (5 * (5 * (5))) := by norm_num
    have hfact : (375 : ℕ).factorization = Finsupp.single 3 1 + (Finsupp.single 5 1 + (Finsupp.single 5 1 + (Finsupp.single 5 1))) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf7 : (375 : ℕ).factorization 7 = 0 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 4375 375 = 0 := by
      unfold branchS
      rw [hpf, hfilter, Finset.sum_singleton, hf7]
      try norm_num
    rw [hS, show (66 / 2 : ℕ) = 33 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 33 = -1 := by
      rw [show (33 : ℕ) = 2 * 16 + 1 from by norm_num, pow_succ, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow, one_mul]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (375,170,85,70)
    r = -5, s = 20, f = 306, g = 68, c1 = 4375 = 5 * (5 * (5 * (5 * (7)))),
    |r-s| = 5^2 with 5 = 1 mod 4,  branchS 4375 375 = 0,  f/2 = 153. -/
theorem no_srglike_375_170_85_70 (A : Matrix (Fin 375) (Fin 375) ℤ)
    (h : SRGLike 375 170 85 70 A) : False := by
  refine branchD_core h (-5) 20 306 68 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨(-3), by norm_num⟩ ⟨2187, by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 5^2 and 5 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 5) (a := 2)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 4375 375 = 0,  f/2 = 153
    have hnorm : (((-5) - 170) * ((-5) - 20) : ℤ).natAbs = 4375 := by norm_num
    rw [hnorm]
    have hpf : (4375 : ℕ).primeFactors = {5, 7} := by
      have hc : (4375 : ℕ) = 5 * (5 * (5 * (5 * (7)))) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({5, 7} : Finset ℕ).filter (fun p => p % 4 = 3)) = {7} := by decide
    have hv : (375 : ℕ) = 3 * (5 * (5 * (5))) := by norm_num
    have hfact : (375 : ℕ).factorization = Finsupp.single 3 1 + (Finsupp.single 5 1 + (Finsupp.single 5 1 + (Finsupp.single 5 1))) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf7 : (375 : ℕ).factorization 7 = 0 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 4375 375 = 0 := by
      unfold branchS
      rw [hpf, hfilter, Finset.sum_singleton, hf7]
      try norm_num
    rw [hS, show (306 / 2 : ℕ) = 153 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 153 = -1 := by
      rw [show (153 : ℕ) = 2 * 76 + 1 from by norm_num, pow_succ, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow, one_mul]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (391,140,39,56)
    r = -21, s = 4, f = 68, g = 322, c1 = 4025 = 5 * (5 * (7 * (23))),
    |r-s| = 5^2 with 5 = 1 mod 4,  branchS 4025 391 = 1,  f/2 = 34. -/
theorem no_srglike_391_140_39_56 (A : Matrix (Fin 391) (Fin 391) ℤ)
    (h : SRGLike 391 140 39 56 A) : False := by
  refine branchD_core h (-21) 4 68 322 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨(-11), by norm_num⟩ ⟨2012, by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 5^2 and 5 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 5) (a := 2)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 4025 391 = 1,  f/2 = 34
    have hnorm : (((-21) - 140) * ((-21) - 4) : ℤ).natAbs = 4025 := by norm_num
    rw [hnorm]
    have hpf : (4025 : ℕ).primeFactors = {5, 7, 23} := by
      have hc : (4025 : ℕ) = 5 * (5 * (7 * (23))) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({5, 7, 23} : Finset ℕ).filter (fun p => p % 4 = 3)) = {7, 23} := by decide
    have hv : (391 : ℕ) = 17 * (23) := by norm_num
    have hfact : (391 : ℕ).factorization = Finsupp.single 17 1 + (Finsupp.single 23 1) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf7 : (391 : ℕ).factorization 7 = 0 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hf23 : (391 : ℕ).factorization 23 = 1 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 4025 391 = 1 := by
      unfold branchS
      rw [hpf, hfilter]
      rw [show ({7, 23} : Finset ℕ) = insert 7 {23} from rfl,
        Finset.sum_insert (by decide), Finset.sum_singleton,
        hf7, hf23]
      try norm_num
    rw [hS, show (68 / 2 : ℕ) = 34 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 34 = 1 := by
      rw [show (34 : ℕ) = 2 * 17 from by norm_num, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (430,390,353,360)
    Brouwer table: complement of (430,39,8,3).
    r = 3, s = -10, f = 300, g = 129, c1 = -5031 = -3 * (3 * (13 * (43))),
    |r-s| = 13^1 with 13 = 1 mod 4,  branchS 5031 430 = 1,  f/2 = 150. -/
theorem no_srglike_430_390_353_360 (A : Matrix (Fin 430) (Fin 430) ℤ)
    (h : SRGLike 430 390 353 360 A) : False := by
  refine branchD_core h 3 (-10) 300 129 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨1, by norm_num⟩ ⟨(-2516), by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 13^1 and 13 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 13) (a := 1)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 5031 430 = 1,  f/2 = 150
    have hnorm : ((3 - 390) * (3 - (-10)) : ℤ).natAbs = 5031 := by norm_num
    rw [hnorm]
    have hpf : (5031 : ℕ).primeFactors = {3, 13, 43} := by
      have hc : (5031 : ℕ) = 3 * (3 * (13 * (43))) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({3, 13, 43} : Finset ℕ).filter (fun p => p % 4 = 3)) = {3, 43} := by decide
    have hv : (430 : ℕ) = 2 * (5 * (43)) := by norm_num
    have hfact : (430 : ℕ).factorization = Finsupp.single 2 1 + (Finsupp.single 5 1 + (Finsupp.single 43 1)) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf3 : (430 : ℕ).factorization 3 = 0 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hf43 : (430 : ℕ).factorization 43 = 1 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 5031 430 = 1 := by
      unfold branchS
      rw [hpf, hfilter]
      rw [show ({3, 43} : Finset ℕ) = insert 3 {43} from rfl,
        Finset.sum_insert (by decide), Finset.sum_singleton,
        hf3, hf43]
      try norm_num
    rw [hS, show (300 / 2 : ℕ) = 150 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 150 = 1 := by
      rw [show (150 : ℕ) = 2 * 75 from by norm_num, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (441,190,89,76)
    r = 19, s = -6, f = 98, g = 342, c1 = -4275 = -3 * (3 * (5 * (5 * (19)))),
    |r-s| = 5^2 with 5 = 1 mod 4,  branchS 4275 441 = 2,  f/2 = 49. -/
theorem no_srglike_441_190_89_76 (A : Matrix (Fin 441) (Fin 441) ℤ)
    (h : SRGLike 441 190 89 76 A) : False := by
  refine branchD_core h 19 (-6) 98 342 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨9, by norm_num⟩ ⟨(-2138), by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 5^2 and 5 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 5) (a := 2)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 4275 441 = 2,  f/2 = 49
    have hnorm : ((19 - 190) * (19 - (-6)) : ℤ).natAbs = 4275 := by norm_num
    rw [hnorm]
    have hpf : (4275 : ℕ).primeFactors = {3, 5, 19} := by
      have hc : (4275 : ℕ) = 3 * (3 * (5 * (5 * (19)))) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({3, 5, 19} : Finset ℕ).filter (fun p => p % 4 = 3)) = {3, 19} := by decide
    have hv : (441 : ℕ) = 3 * (3 * (7 * (7))) := by norm_num
    have hfact : (441 : ℕ).factorization = Finsupp.single 3 1 + (Finsupp.single 3 1 + (Finsupp.single 7 1 + (Finsupp.single 7 1))) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf3 : (441 : ℕ).factorization 3 = 2 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hf19 : (441 : ℕ).factorization 19 = 0 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 4275 441 = 2 := by
      unfold branchS
      rw [hpf, hfilter]
      rw [show ({3, 19} : Finset ℕ) = insert 3 {19} from rfl,
        Finset.sum_insert (by decide), Finset.sum_singleton,
        hf3, hf19]
      try norm_num
    rw [hS, show (98 / 2 : ℕ) = 49 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 49 = -1 := by
      rw [show (49 : ℕ) = 2 * 24 + 1 from by norm_num, pow_succ, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow, one_mul]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (494,408,337,336)
    Brouwer table: complement of (494,85,12,15).
    r = 9, s = -8, f = 208, g = 285, c1 = -6783 = -3 * (7 * (17 * (19))),
    |r-s| = 17^1 with 17 = 1 mod 4,  branchS 6783 494 = 1,  f/2 = 104. -/
theorem no_srglike_494_408_337_336 (A : Matrix (Fin 494) (Fin 494) ℤ)
    (h : SRGLike 494 408 337 336 A) : False := by
  refine branchD_core h 9 (-8) 208 285 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨4, by norm_num⟩ ⟨(-3392), by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 17^1 and 17 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 17) (a := 1)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 6783 494 = 1,  f/2 = 104
    have hnorm : ((9 - 408) * (9 - (-8)) : ℤ).natAbs = 6783 := by norm_num
    rw [hnorm]
    have hpf : (6783 : ℕ).primeFactors = {3, 7, 17, 19} := by
      have hc : (6783 : ℕ) = 3 * (7 * (17 * (19))) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({3, 7, 17, 19} : Finset ℕ).filter (fun p => p % 4 = 3)) = {3, 7, 19} := by decide
    have hv : (494 : ℕ) = 2 * (13 * (19)) := by norm_num
    have hfact : (494 : ℕ).factorization = Finsupp.single 2 1 + (Finsupp.single 13 1 + (Finsupp.single 19 1)) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf3 : (494 : ℕ).factorization 3 = 0 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hf7 : (494 : ℕ).factorization 7 = 0 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hf19 : (494 : ℕ).factorization 19 = 1 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 6783 494 = 1 := by
      unfold branchS
      rw [hpf, hfilter]
      rw [show ({3, 7, 19} : Finset ℕ) = insert 3 {7, 19} from rfl,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        hf3, hf7, hf19]
      try norm_num
    rw [hS, show (208 / 2 : ℕ) = 104 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 104 = 1 := by
      rw [show (104 : ℕ) = 2 * 52 from by norm_num, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (507,44,1,4)
    r = 5, s = -8, f = 308, g = 198, c1 = -507 = -3 * (13 * (13)),
    |r-s| = 13^1 with 13 = 1 mod 4,  branchS 507 507 = 1,  f/2 = 154. -/
theorem no_srglike_507_44_1_4 (A : Matrix (Fin 507) (Fin 507) ℤ)
    (h : SRGLike 507 44 1 4 A) : False := by
  refine branchD_core h 5 (-8) 308 198 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨2, by norm_num⟩ ⟨(-254), by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 13^1 and 13 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 13) (a := 1)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 507 507 = 1,  f/2 = 154
    have hnorm : ((5 - 44) * (5 - (-8)) : ℤ).natAbs = 507 := by norm_num
    rw [hnorm]
    have hpf : (507 : ℕ).primeFactors = {3, 13} := by
      have hc : (507 : ℕ) = 3 * (13 * (13)) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({3, 13} : Finset ℕ).filter (fun p => p % 4 = 3)) = {3} := by decide
    have hv : (507 : ℕ) = 3 * (13 * (13)) := by norm_num
    have hfact : (507 : ℕ).factorization = Finsupp.single 3 1 + (Finsupp.single 13 1 + (Finsupp.single 13 1)) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf3 : (507 : ℕ).factorization 3 = 1 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 507 507 = 1 := by
      unfold branchS
      rw [hpf, hfilter, Finset.sum_singleton, hf3]
      try norm_num
    rw [hS, show (308 / 2 : ℕ) = 154 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 154 = 1 := by
      rw [show (154 : ℕ) = 2 * 77 from by norm_num, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (616,410,261,296)
    Brouwer table: complement of (616,205,90,57).
    r = 3, s = -38, f = 560, g = 55, c1 = -16687 = -11 * (37 * (41)),
    |r-s| = 41^1 with 41 = 1 mod 4,  branchS 16687 616 = 1,  f/2 = 280. -/
theorem no_srglike_616_410_261_296 (A : Matrix (Fin 616) (Fin 616) ℤ)
    (h : SRGLike 616 410 261 296 A) : False := by
  refine branchD_core h 3 (-38) 560 55 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨1, by norm_num⟩ ⟨(-8344), by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 41^1 and 41 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 41) (a := 1)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 16687 616 = 1,  f/2 = 280
    have hnorm : ((3 - 410) * (3 - (-38)) : ℤ).natAbs = 16687 := by norm_num
    rw [hnorm]
    have hpf : (16687 : ℕ).primeFactors = {11, 37, 41} := by
      have hc : (16687 : ℕ) = 11 * (37 * (41)) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({11, 37, 41} : Finset ℕ).filter (fun p => p % 4 = 3)) = {11} := by decide
    have hv : (616 : ℕ) = 2 * (2 * (2 * (7 * (11)))) := by norm_num
    have hfact : (616 : ℕ).factorization = Finsupp.single 2 1 + (Finsupp.single 2 1 + (Finsupp.single 2 1 + (Finsupp.single 7 1 + (Finsupp.single 11 1)))) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf11 : (616 : ℕ).factorization 11 = 1 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 16687 616 = 1 := by
      unfold branchS
      rw [hpf, hfilter, Finset.sum_singleton, hf11]
      try norm_num
    rw [hS, show (560 / 2 : ℕ) = 280 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 280 = 1 := by
      rw [show (280 : ℕ) = 2 * 140 from by norm_num, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (625,130,15,30)
    r = 5, s = -20, f = 494, g = 130, c1 = -3125 = -5 * (5 * (5 * (5 * (5)))),
    |r-s| = 5^2 with 5 = 1 mod 4,  branchS 3125 625 = 0,  f/2 = 247. -/
theorem no_srglike_625_130_15_30 (A : Matrix (Fin 625) (Fin 625) ℤ)
    (h : SRGLike 625 130 15 30 A) : False := by
  refine branchD_core h 5 (-20) 494 130 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨2, by norm_num⟩ ⟨(-1563), by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 5^2 and 5 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 5) (a := 2)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 3125 625 = 0,  f/2 = 247
    have hnorm : ((5 - 130) * (5 - (-20)) : ℤ).natAbs = 3125 := by norm_num
    rw [hnorm]
    have hpf : (3125 : ℕ).primeFactors = {5} := by
      have hc : (3125 : ℕ) = 5 * (5 * (5 * (5 * (5)))) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({5} : Finset ℕ).filter (fun p => p % 4 = 3)) = ∅ := by decide
    have hS : branchS 3125 625 = 0 := by
      unfold branchS
      rw [hpf, hfilter, Finset.sum_empty]
      try norm_num
    rw [hS, show (494 / 2 : ℕ) = 247 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 247 = -1 := by
      rw [show (247 : ℕ) = 2 * 123 + 1 from by norm_num, pow_succ, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow, one_mul]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (625,182,45,56)
    r = 7, s = -18, f = 442, g = 182, c1 = -4375 = -5 * (5 * (5 * (5 * (7)))),
    |r-s| = 5^2 with 5 = 1 mod 4,  branchS 4375 625 = 0,  f/2 = 221. -/
theorem no_srglike_625_182_45_56 (A : Matrix (Fin 625) (Fin 625) ℤ)
    (h : SRGLike 625 182 45 56 A) : False := by
  refine branchD_core h 7 (-18) 442 182 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨3, by norm_num⟩ ⟨(-2188), by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 5^2 and 5 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 5) (a := 2)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 4375 625 = 0,  f/2 = 221
    have hnorm : ((7 - 182) * (7 - (-18)) : ℤ).natAbs = 4375 := by norm_num
    rw [hnorm]
    have hpf : (4375 : ℕ).primeFactors = {5, 7} := by
      have hc : (4375 : ℕ) = 5 * (5 * (5 * (5 * (7)))) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({5, 7} : Finset ℕ).filter (fun p => p % 4 = 3)) = {7} := by decide
    have hv : (625 : ℕ) = 5 * (5 * (5 * (5))) := by norm_num
    have hfact : (625 : ℕ).factorization = Finsupp.single 5 1 + (Finsupp.single 5 1 + (Finsupp.single 5 1 + (Finsupp.single 5 1))) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf7 : (625 : ℕ).factorization 7 = 0 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 4375 625 = 0 := by
      unfold branchS
      rw [hpf, hfilter, Finset.sum_singleton, hf7]
      try norm_num
    rw [hS, show (442 / 2 : ℕ) = 221 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 221 = -1 := by
      rw [show (221 : ℕ) = 2 * 110 + 1 from by norm_num, pow_succ, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow, one_mul]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (625,234,83,90)
    r = 9, s = -16, f = 390, g = 234, c1 = -5625 = -3 * (3 * (5 * (5 * (5 * (5))))),
    |r-s| = 5^2 with 5 = 1 mod 4,  branchS 5625 625 = 0,  f/2 = 195. -/
theorem no_srglike_625_234_83_90 (A : Matrix (Fin 625) (Fin 625) ℤ)
    (h : SRGLike 625 234 83 90 A) : False := by
  refine branchD_core h 9 (-16) 390 234 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨4, by norm_num⟩ ⟨(-2813), by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 5^2 and 5 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 5) (a := 2)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 5625 625 = 0,  f/2 = 195
    have hnorm : ((9 - 234) * (9 - (-16)) : ℤ).natAbs = 5625 := by norm_num
    rw [hnorm]
    have hpf : (5625 : ℕ).primeFactors = {3, 5} := by
      have hc : (5625 : ℕ) = 3 * (3 * (5 * (5 * (5 * (5))))) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({3, 5} : Finset ℕ).filter (fun p => p % 4 = 3)) = {3} := by decide
    have hv : (625 : ℕ) = 5 * (5 * (5 * (5))) := by norm_num
    have hfact : (625 : ℕ).factorization = Finsupp.single 5 1 + (Finsupp.single 5 1 + (Finsupp.single 5 1 + (Finsupp.single 5 1))) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf3 : (625 : ℕ).factorization 3 = 0 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 5625 625 = 0 := by
      unfold branchS
      rw [hpf, hfilter, Finset.sum_singleton, hf3]
      try norm_num
    rw [hS, show (390 / 2 : ℕ) = 195 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 195 = -1 := by
      rw [show (195 : ℕ) = 2 * 97 + 1 from by norm_num, pow_succ, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow, one_mul]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (625,286,129,132)
    r = 11, s = -14, f = 338, g = 286, c1 = -6875 = -5 * (5 * (5 * (5 * (11)))),
    |r-s| = 5^2 with 5 = 1 mod 4,  branchS 6875 625 = 0,  f/2 = 169. -/
theorem no_srglike_625_286_129_132 (A : Matrix (Fin 625) (Fin 625) ℤ)
    (h : SRGLike 625 286 129 132 A) : False := by
  refine branchD_core h 11 (-14) 338 286 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨5, by norm_num⟩ ⟨(-3438), by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 5^2 and 5 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 5) (a := 2)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 6875 625 = 0,  f/2 = 169
    have hnorm : ((11 - 286) * (11 - (-14)) : ℤ).natAbs = 6875 := by norm_num
    rw [hnorm]
    have hpf : (6875 : ℕ).primeFactors = {5, 11} := by
      have hc : (6875 : ℕ) = 5 * (5 * (5 * (5 * (11)))) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({5, 11} : Finset ℕ).filter (fun p => p % 4 = 3)) = {11} := by decide
    have hv : (625 : ℕ) = 5 * (5 * (5 * (5))) := by norm_num
    have hfact : (625 : ℕ).factorization = Finsupp.single 5 1 + (Finsupp.single 5 1 + (Finsupp.single 5 1 + (Finsupp.single 5 1))) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf11 : (625 : ℕ).factorization 11 = 0 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 6875 625 = 0 := by
      unfold branchS
      rw [hpf, hfilter, Finset.sum_singleton, hf11]
      try norm_num
    rw [hS, show (338 / 2 : ℕ) = 169 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 169 = -1 := by
      rw [show (169 : ℕ) = 2 * 84 + 1 from by norm_num, pow_succ, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow, one_mul]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (630,68,1,8)
    r = 5, s = -12, f = 440, g = 189, c1 = -1071 = -3 * (3 * (7 * (17))),
    |r-s| = 17^1 with 17 = 1 mod 4,  branchS 1071 630 = 3,  f/2 = 220. -/
theorem no_srglike_630_68_1_8 (A : Matrix (Fin 630) (Fin 630) ℤ)
    (h : SRGLike 630 68 1 8 A) : False := by
  refine branchD_core h 5 (-12) 440 189 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨2, by norm_num⟩ ⟨(-536), by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 17^1 and 17 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 17) (a := 1)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 1071 630 = 3,  f/2 = 220
    have hnorm : ((5 - 68) * (5 - (-12)) : ℤ).natAbs = 1071 := by norm_num
    rw [hnorm]
    have hpf : (1071 : ℕ).primeFactors = {3, 7, 17} := by
      have hc : (1071 : ℕ) = 3 * (3 * (7 * (17))) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({3, 7, 17} : Finset ℕ).filter (fun p => p % 4 = 3)) = {3, 7} := by decide
    have hv : (630 : ℕ) = 2 * (3 * (3 * (5 * (7)))) := by norm_num
    have hfact : (630 : ℕ).factorization = Finsupp.single 2 1 + (Finsupp.single 3 1 + (Finsupp.single 3 1 + (Finsupp.single 5 1 + (Finsupp.single 7 1)))) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf3 : (630 : ℕ).factorization 3 = 2 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hf7 : (630 : ℕ).factorization 7 = 1 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 1071 630 = 3 := by
      unfold branchS
      rw [hpf, hfilter]
      rw [show ({3, 7} : Finset ℕ) = insert 3 {7} from rfl,
        Finset.sum_insert (by decide), Finset.sum_singleton,
        hf3, hf7]
      try norm_num
    rw [hS, show (440 / 2 : ℕ) = 220 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 220 = 1 := by
      rw [show (220 : ℕ) = 2 * 110 from by norm_num, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (690,318,121,168)
    r = 3, s = -50, f = 644, g = 45, c1 = -16695 = -3 * (3 * (5 * (7 * (53)))),
    |r-s| = 53^1 with 53 = 1 mod 4,  branchS 16695 690 = 1,  f/2 = 322. -/
theorem no_srglike_690_318_121_168 (A : Matrix (Fin 690) (Fin 690) ℤ)
    (h : SRGLike 690 318 121 168 A) : False := by
  refine branchD_core h 3 (-50) 644 45 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨1, by norm_num⟩ ⟨(-8348), by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 53^1 and 53 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 53) (a := 1)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 16695 690 = 1,  f/2 = 322
    have hnorm : ((3 - 318) * (3 - (-50)) : ℤ).natAbs = 16695 := by norm_num
    rw [hnorm]
    have hpf : (16695 : ℕ).primeFactors = {3, 5, 7, 53} := by
      have hc : (16695 : ℕ) = 3 * (3 * (5 * (7 * (53)))) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({3, 5, 7, 53} : Finset ℕ).filter (fun p => p % 4 = 3)) = {3, 7} := by decide
    have hv : (690 : ℕ) = 2 * (3 * (5 * (23))) := by norm_num
    have hfact : (690 : ℕ).factorization = Finsupp.single 2 1 + (Finsupp.single 3 1 + (Finsupp.single 5 1 + (Finsupp.single 23 1))) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf3 : (690 : ℕ).factorization 3 = 1 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hf7 : (690 : ℕ).factorization 7 = 0 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 16695 690 = 1 := by
      unfold branchS
      rw [hpf, hfilter]
      rw [show ({3, 7} : Finset ℕ) = insert 3 {7} from rfl,
        Finset.sum_insert (by decide), Finset.sum_singleton,
        hf3, hf7]
      try norm_num
    rw [hS, show (644 / 2 : ℕ) = 322 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 322 = 1 := by
      rw [show (322 : ℕ) = 2 * 161 from by norm_num, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (721,220,69,66)
    r = -11, s = 14, f = 412, g = 308, c1 = 5775 = 3 * (5 * (5 * (7 * (11)))),
    |r-s| = 5^2 with 5 = 1 mod 4,  branchS 5775 721 = 1,  f/2 = 206. -/
theorem no_srglike_721_220_69_66 (A : Matrix (Fin 721) (Fin 721) ℤ)
    (h : SRGLike 721 220 69 66 A) : False := by
  refine branchD_core h (-11) 14 412 308 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨(-6), by norm_num⟩ ⟨2887, by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 5^2 and 5 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 5) (a := 2)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 5775 721 = 1,  f/2 = 206
    have hnorm : (((-11) - 220) * ((-11) - 14) : ℤ).natAbs = 5775 := by norm_num
    rw [hnorm]
    have hpf : (5775 : ℕ).primeFactors = {3, 5, 7, 11} := by
      have hc : (5775 : ℕ) = 3 * (5 * (5 * (7 * (11)))) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({3, 5, 7, 11} : Finset ℕ).filter (fun p => p % 4 = 3)) = {3, 7, 11} := by decide
    have hv : (721 : ℕ) = 7 * (103) := by norm_num
    have hfact : (721 : ℕ).factorization = Finsupp.single 7 1 + (Finsupp.single 103 1) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf3 : (721 : ℕ).factorization 3 = 0 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hf7 : (721 : ℕ).factorization 7 = 1 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hf11 : (721 : ℕ).factorization 11 = 0 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 5775 721 = 1 := by
      unfold branchS
      rw [hpf, hfilter]
      rw [show ({3, 7, 11} : Finset ℕ) = insert 3 {7, 11} from rfl,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        hf3, hf7, hf11]
      try norm_num
    rw [hS, show (412 / 2 : ℕ) = 206 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 206 = 1 := by
      rw [show (206 : ℕ) = 2 * 103 from by norm_num, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (750,210,55,60)
    r = -15, s = 10, f = 308, g = 441, c1 = 5625 = 3 * (3 * (5 * (5 * (5 * (5))))),
    |r-s| = 5^2 with 5 = 1 mod 4,  branchS 5625 750 = 1,  f/2 = 154. -/
theorem no_srglike_750_210_55_60 (A : Matrix (Fin 750) (Fin 750) ℤ)
    (h : SRGLike 750 210 55 60 A) : False := by
  refine branchD_core h (-15) 10 308 441 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨(-8), by norm_num⟩ ⟨2812, by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 5^2 and 5 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 5) (a := 2)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 5625 750 = 1,  f/2 = 154
    have hnorm : (((-15) - 210) * ((-15) - 10) : ℤ).natAbs = 5625 := by norm_num
    rw [hnorm]
    have hpf : (5625 : ℕ).primeFactors = {3, 5} := by
      have hc : (5625 : ℕ) = 3 * (3 * (5 * (5 * (5 * (5))))) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({3, 5} : Finset ℕ).filter (fun p => p % 4 = 3)) = {3} := by decide
    have hv : (750 : ℕ) = 2 * (3 * (5 * (5 * (5)))) := by norm_num
    have hfact : (750 : ℕ).factorization = Finsupp.single 2 1 + (Finsupp.single 3 1 + (Finsupp.single 5 1 + (Finsupp.single 5 1 + (Finsupp.single 5 1)))) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf3 : (750 : ℕ).factorization 3 = 1 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 5625 750 = 1 := by
      unfold branchS
      rw [hpf, hfilter, Finset.sum_singleton, hf3]
      try norm_num
    rw [hS, show (308 / 2 : ℕ) = 154 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 154 = 1 := by
      rw [show (154 : ℕ) = 2 * 77 from by norm_num, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (750,214,63,60)
    r = -11, s = 14, f = 428, g = 321, c1 = 5625 = 3 * (3 * (5 * (5 * (5 * (5))))),
    |r-s| = 5^2 with 5 = 1 mod 4,  branchS 5625 750 = 1,  f/2 = 214. -/
theorem no_srglike_750_214_63_60 (A : Matrix (Fin 750) (Fin 750) ℤ)
    (h : SRGLike 750 214 63 60 A) : False := by
  refine branchD_core h (-11) 14 428 321 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨(-6), by norm_num⟩ ⟨2812, by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 5^2 and 5 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 5) (a := 2)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 5625 750 = 1,  f/2 = 214
    have hnorm : (((-11) - 214) * ((-11) - 14) : ℤ).natAbs = 5625 := by norm_num
    rw [hnorm]
    have hpf : (5625 : ℕ).primeFactors = {3, 5} := by
      have hc : (5625 : ℕ) = 3 * (3 * (5 * (5 * (5 * (5))))) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({3, 5} : Finset ℕ).filter (fun p => p % 4 = 3)) = {3} := by decide
    have hv : (750 : ℕ) = 2 * (3 * (5 * (5 * (5)))) := by norm_num
    have hfact : (750 : ℕ).factorization = Finsupp.single 2 1 + (Finsupp.single 3 1 + (Finsupp.single 5 1 + (Finsupp.single 5 1 + (Finsupp.single 5 1)))) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf3 : (750 : ℕ).factorization 3 = 1 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 5625 750 = 1 := by
      unfold branchS
      rw [hpf, hfilter, Finset.sum_singleton, hf3]
      try norm_num
    rw [hS, show (428 / 2 : ℕ) = 214 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 214 = 1 := by
      rw [show (214 : ℕ) = 2 * 107 from by norm_num, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (780,410,229,200)
    Brouwer table: complement of (780,369,158,189).
    r = 35, s = -6, f = 104, g = 675, c1 = -15375 = -3 * (5 * (5 * (5 * (41)))),
    |r-s| = 41^1 with 41 = 1 mod 4,  branchS 15375 780 = 1,  f/2 = 52. -/
theorem no_srglike_780_410_229_200 (A : Matrix (Fin 780) (Fin 780) ℤ)
    (h : SRGLike 780 410 229 200 A) : False := by
  refine branchD_core h 35 (-6) 104 675 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨17, by norm_num⟩ ⟨(-7688), by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 41^1 and 41 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 41) (a := 1)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 15375 780 = 1,  f/2 = 52
    have hnorm : ((35 - 410) * (35 - (-6)) : ℤ).natAbs = 15375 := by norm_num
    rw [hnorm]
    have hpf : (15375 : ℕ).primeFactors = {3, 5, 41} := by
      have hc : (15375 : ℕ) = 3 * (5 * (5 * (5 * (41)))) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({3, 5, 41} : Finset ℕ).filter (fun p => p % 4 = 3)) = {3} := by decide
    have hv : (780 : ℕ) = 2 * (2 * (3 * (5 * (13)))) := by norm_num
    have hfact : (780 : ℕ).factorization = Finsupp.single 2 1 + (Finsupp.single 2 1 + (Finsupp.single 3 1 + (Finsupp.single 5 1 + (Finsupp.single 13 1)))) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf3 : (780 : ℕ).factorization 3 = 1 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 15375 780 = 1 := by
      unfold branchS
      rw [hpf, hfilter, Finset.sum_singleton, hf3]
      try norm_num
    rw [hS, show (104 / 2 : ℕ) = 52 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 52 = 1 := by
      rw [show (52 : ℕ) = 2 * 26 from by norm_num, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (841,150,11,30)
    r = 5, s = -24, f = 690, g = 150, c1 = -4205 = -5 * (29 * (29)),
    |r-s| = 29^1 with 29 = 1 mod 4,  branchS 4205 841 = 0,  f/2 = 345. -/
theorem no_srglike_841_150_11_30 (A : Matrix (Fin 841) (Fin 841) ℤ)
    (h : SRGLike 841 150 11 30 A) : False := by
  refine branchD_core h 5 (-24) 690 150 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨2, by norm_num⟩ ⟨(-2103), by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 29^1 and 29 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 29) (a := 1)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 4205 841 = 0,  f/2 = 345
    have hnorm : ((5 - 150) * (5 - (-24)) : ℤ).natAbs = 4205 := by norm_num
    rw [hnorm]
    have hpf : (4205 : ℕ).primeFactors = {5, 29} := by
      have hc : (4205 : ℕ) = 5 * (29 * (29)) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({5, 29} : Finset ℕ).filter (fun p => p % 4 = 3)) = ∅ := by decide
    have hS : branchS 4205 841 = 0 := by
      unfold branchS
      rw [hpf, hfilter, Finset.sum_empty]
      try norm_num
    rw [hS, show (690 / 2 : ℕ) = 345 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 345 = -1 := by
      rw [show (345 : ℕ) = 2 * 172 + 1 from by norm_num, pow_succ, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow, one_mul]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (841,210,41,56)
    r = 7, s = -22, f = 630, g = 210, c1 = -5887 = -7 * (29 * (29)),
    |r-s| = 29^1 with 29 = 1 mod 4,  branchS 5887 841 = 0,  f/2 = 315. -/
theorem no_srglike_841_210_41_56 (A : Matrix (Fin 841) (Fin 841) ℤ)
    (h : SRGLike 841 210 41 56 A) : False := by
  refine branchD_core h 7 (-22) 630 210 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨3, by norm_num⟩ ⟨(-2944), by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 29^1 and 29 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 29) (a := 1)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 5887 841 = 0,  f/2 = 315
    have hnorm : ((7 - 210) * (7 - (-22)) : ℤ).natAbs = 5887 := by norm_num
    rw [hnorm]
    have hpf : (5887 : ℕ).primeFactors = {7, 29} := by
      have hc : (5887 : ℕ) = 7 * (29 * (29)) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({7, 29} : Finset ℕ).filter (fun p => p % 4 = 3)) = {7} := by decide
    have hv : (841 : ℕ) = 29 * (29) := by norm_num
    have hfact : (841 : ℕ).factorization = Finsupp.single 29 1 + (Finsupp.single 29 1) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf7 : (841 : ℕ).factorization 7 = 0 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 5887 841 = 0 := by
      unfold branchS
      rw [hpf, hfilter, Finset.sum_singleton, hf7]
      try norm_num
    rw [hS, show (630 / 2 : ℕ) = 315 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 315 = -1 := by
      rw [show (315 : ℕ) = 2 * 157 + 1 from by norm_num, pow_succ, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow, one_mul]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (841,270,79,90)
    r = 9, s = -20, f = 570, g = 270, c1 = -7569 = -3 * (3 * (29 * (29))),
    |r-s| = 29^1 with 29 = 1 mod 4,  branchS 7569 841 = 0,  f/2 = 285. -/
theorem no_srglike_841_270_79_90 (A : Matrix (Fin 841) (Fin 841) ℤ)
    (h : SRGLike 841 270 79 90 A) : False := by
  refine branchD_core h 9 (-20) 570 270 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨4, by norm_num⟩ ⟨(-3785), by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 29^1 and 29 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 29) (a := 1)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 7569 841 = 0,  f/2 = 285
    have hnorm : ((9 - 270) * (9 - (-20)) : ℤ).natAbs = 7569 := by norm_num
    rw [hnorm]
    have hpf : (7569 : ℕ).primeFactors = {3, 29} := by
      have hc : (7569 : ℕ) = 3 * (3 * (29 * (29))) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({3, 29} : Finset ℕ).filter (fun p => p % 4 = 3)) = {3} := by decide
    have hv : (841 : ℕ) = 29 * (29) := by norm_num
    have hfact : (841 : ℕ).factorization = Finsupp.single 29 1 + (Finsupp.single 29 1) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf3 : (841 : ℕ).factorization 3 = 0 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 7569 841 = 0 := by
      unfold branchS
      rw [hpf, hfilter, Finset.sum_singleton, hf3]
      try norm_num
    rw [hS, show (570 / 2 : ℕ) = 285 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 285 = -1 := by
      rw [show (285 : ℕ) = 2 * 142 + 1 from by norm_num, pow_succ, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow, one_mul]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (841,330,125,132)
    r = 11, s = -18, f = 510, g = 330, c1 = -9251 = -11 * (29 * (29)),
    |r-s| = 29^1 with 29 = 1 mod 4,  branchS 9251 841 = 0,  f/2 = 255. -/
theorem no_srglike_841_330_125_132 (A : Matrix (Fin 841) (Fin 841) ℤ)
    (h : SRGLike 841 330 125 132 A) : False := by
  refine branchD_core h 11 (-18) 510 330 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨5, by norm_num⟩ ⟨(-4626), by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 29^1 and 29 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 29) (a := 1)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 9251 841 = 0,  f/2 = 255
    have hnorm : ((11 - 330) * (11 - (-18)) : ℤ).natAbs = 9251 := by norm_num
    rw [hnorm]
    have hpf : (9251 : ℕ).primeFactors = {11, 29} := by
      have hc : (9251 : ℕ) = 11 * (29 * (29)) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({11, 29} : Finset ℕ).filter (fun p => p % 4 = 3)) = {11} := by decide
    have hv : (841 : ℕ) = 29 * (29) := by norm_num
    have hfact : (841 : ℕ).factorization = Finsupp.single 29 1 + (Finsupp.single 29 1) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf11 : (841 : ℕ).factorization 11 = 0 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 9251 841 = 0 := by
      unfold branchS
      rw [hpf, hfilter, Finset.sum_singleton, hf11]
      try norm_num
    rw [hS, show (510 / 2 : ℕ) = 255 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 255 = -1 := by
      rw [show (255 : ℕ) = 2 * 127 + 1 from by norm_num, pow_succ, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow, one_mul]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (841,390,179,182)
    r = 13, s = -16, f = 450, g = 390, c1 = -10933 = -13 * (29 * (29)),
    |r-s| = 29^1 with 29 = 1 mod 4,  branchS 10933 841 = 0,  f/2 = 225. -/
theorem no_srglike_841_390_179_182 (A : Matrix (Fin 841) (Fin 841) ℤ)
    (h : SRGLike 841 390 179 182 A) : False := by
  refine branchD_core h 13 (-16) 450 390 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨6, by norm_num⟩ ⟨(-5467), by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 29^1 and 29 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 29) (a := 1)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 10933 841 = 0,  f/2 = 225
    have hnorm : ((13 - 390) * (13 - (-16)) : ℤ).natAbs = 10933 := by norm_num
    rw [hnorm]
    have hpf : (10933 : ℕ).primeFactors = {13, 29} := by
      have hc : (10933 : ℕ) = 13 * (29 * (29)) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({13, 29} : Finset ℕ).filter (fun p => p % 4 = 3)) = ∅ := by decide
    have hS : branchS 10933 841 = 0 := by
      unfold branchS
      rw [hpf, hfilter, Finset.sum_empty]
      try norm_num
    rw [hS, show (450 / 2 : ℕ) = 225 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 225 = -1 := by
      rw [show (225 : ℕ) = 2 * 112 + 1 from by norm_num, pow_succ, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow, one_mul]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (871,348,137,140)
    r = 13, s = -16, f = 468, g = 402, c1 = -9715 = -5 * (29 * (67)),
    |r-s| = 29^1 with 29 = 1 mod 4,  branchS 9715 871 = 1,  f/2 = 234. -/
theorem no_srglike_871_348_137_140 (A : Matrix (Fin 871) (Fin 871) ℤ)
    (h : SRGLike 871 348 137 140 A) : False := by
  refine branchD_core h 13 (-16) 468 402 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨6, by norm_num⟩ ⟨(-4858), by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 29^1 and 29 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 29) (a := 1)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 9715 871 = 1,  f/2 = 234
    have hnorm : ((13 - 348) * (13 - (-16)) : ℤ).natAbs = 9715 := by norm_num
    rw [hnorm]
    have hpf : (9715 : ℕ).primeFactors = {5, 29, 67} := by
      have hc : (9715 : ℕ) = 5 * (29 * (67)) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({5, 29, 67} : Finset ℕ).filter (fun p => p % 4 = 3)) = {67} := by decide
    have hv : (871 : ℕ) = 13 * (67) := by norm_num
    have hfact : (871 : ℕ).factorization = Finsupp.single 13 1 + (Finsupp.single 67 1) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf67 : (871 : ℕ).factorization 67 = 1 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 9715 871 = 1 := by
      unfold branchS
      rw [hpf, hfilter, Finset.sum_singleton, hf67]
      try norm_num
    rw [hS, show (468 / 2 : ℕ) = 234 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 234 = 1 := by
      rw [show (234 : ℕ) = 2 * 117 from by norm_num, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (875,184,33,40)
    r = 9, s = -16, f = 552, g = 322, c1 = -4375 = -5 * (5 * (5 * (5 * (7)))),
    |r-s| = 5^2 with 5 = 1 mod 4,  branchS 4375 875 = 1,  f/2 = 276. -/
theorem no_srglike_875_184_33_40 (A : Matrix (Fin 875) (Fin 875) ℤ)
    (h : SRGLike 875 184 33 40 A) : False := by
  refine branchD_core h 9 (-16) 552 322 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨4, by norm_num⟩ ⟨(-2188), by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 5^2 and 5 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 5) (a := 2)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 4375 875 = 1,  f/2 = 276
    have hnorm : ((9 - 184) * (9 - (-16)) : ℤ).natAbs = 4375 := by norm_num
    rw [hnorm]
    have hpf : (4375 : ℕ).primeFactors = {5, 7} := by
      have hc : (4375 : ℕ) = 5 * (5 * (5 * (5 * (7)))) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({5, 7} : Finset ℕ).filter (fun p => p % 4 = 3)) = {7} := by decide
    have hv : (875 : ℕ) = 5 * (5 * (5 * (7))) := by norm_num
    have hfact : (875 : ℕ).factorization = Finsupp.single 5 1 + (Finsupp.single 5 1 + (Finsupp.single 5 1 + (Finsupp.single 7 1))) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf7 : (875 : ℕ).factorization 7 = 1 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 4375 875 = 1 := by
      unfold branchS
      rw [hpf, hfilter, Finset.sum_singleton, hf7]
      try norm_num
    rw [hS, show (552 / 2 : ℕ) = 276 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 276 = 1 := by
      rw [show (276 : ℕ) = 2 * 138 from by norm_num, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (931,180,29,36)
    r = 9, s = -16, f = 588, g = 342, c1 = -4275 = -3 * (3 * (5 * (5 * (19)))),
    |r-s| = 5^2 with 5 = 1 mod 4,  branchS 4275 931 = 1,  f/2 = 294. -/
theorem no_srglike_931_180_29_36 (A : Matrix (Fin 931) (Fin 931) ℤ)
    (h : SRGLike 931 180 29 36 A) : False := by
  refine branchD_core h 9 (-16) 588 342 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨4, by norm_num⟩ ⟨(-2138), by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 5^2 and 5 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 5) (a := 2)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 4275 931 = 1,  f/2 = 294
    have hnorm : ((9 - 180) * (9 - (-16)) : ℤ).natAbs = 4275 := by norm_num
    rw [hnorm]
    have hpf : (4275 : ℕ).primeFactors = {3, 5, 19} := by
      have hc : (4275 : ℕ) = 3 * (3 * (5 * (5 * (19)))) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({3, 5, 19} : Finset ℕ).filter (fun p => p % 4 = 3)) = {3, 19} := by decide
    have hv : (931 : ℕ) = 7 * (7 * (19)) := by norm_num
    have hfact : (931 : ℕ).factorization = Finsupp.single 7 1 + (Finsupp.single 7 1 + (Finsupp.single 19 1)) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf3 : (931 : ℕ).factorization 3 = 0 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hf19 : (931 : ℕ).factorization 19 = 1 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 4275 931 = 1 := by
      unfold branchS
      rw [hpf, hfilter]
      rw [show ({3, 19} : Finset ℕ) = insert 3 {19} from rfl,
        Finset.sum_insert (by decide), Finset.sum_singleton,
        hf3, hf19]
      try norm_num
    rw [hS, show (588 / 2 : ℕ) = 294 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 294 = 1 := by
      rw [show (294 : ℕ) = 2 * 147 from by norm_num, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (1026,574,309,336)
    Brouwer table: complement of (1026,451,212,187).
    r = 7, s = -34, f = 836, g = 189, c1 = -23247 = -3 * (3 * (3 * (3 * (7 * (41))))),
    |r-s| = 41^1 with 41 = 1 mod 4,  branchS 23247 1026 = 3,  f/2 = 418. -/
theorem no_srglike_1026_574_309_336 (A : Matrix (Fin 1026) (Fin 1026) ℤ)
    (h : SRGLike 1026 574 309 336 A) : False := by
  refine branchD_core h 7 (-34) 836 189 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨3, by norm_num⟩ ⟨(-11624), by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 41^1 and 41 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 41) (a := 1)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 23247 1026 = 3,  f/2 = 418
    have hnorm : ((7 - 574) * (7 - (-34)) : ℤ).natAbs = 23247 := by norm_num
    rw [hnorm]
    have hpf : (23247 : ℕ).primeFactors = {3, 7, 41} := by
      have hc : (23247 : ℕ) = 3 * (3 * (3 * (3 * (7 * (41))))) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({3, 7, 41} : Finset ℕ).filter (fun p => p % 4 = 3)) = {3, 7} := by decide
    have hv : (1026 : ℕ) = 2 * (3 * (3 * (3 * (19)))) := by norm_num
    have hfact : (1026 : ℕ).factorization = Finsupp.single 2 1 + (Finsupp.single 3 1 + (Finsupp.single 3 1 + (Finsupp.single 3 1 + (Finsupp.single 19 1)))) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf3 : (1026 : ℕ).factorization 3 = 3 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hf7 : (1026 : ℕ).factorization 7 = 0 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 23247 1026 = 3 := by
      unfold branchS
      rw [hpf, hfilter]
      rw [show ({3, 7} : Finset ℕ) = insert 3 {7} from rfl,
        Finset.sum_insert (by decide), Finset.sum_singleton,
        hf3, hf7]
      try norm_num
    rw [hS, show (836 / 2 : ℕ) = 418 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 418 = 1 := by
      rw [show (418 : ℕ) = 2 * 209 from by norm_num, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (1148,666,379,396)
    Brouwer table: complement of (1148,481,210,195).
    r = -27, s = 10, f = 328, g = 819, c1 = 25641 = 3 * (3 * (7 * (11 * (37)))),
    |r-s| = 37^1 with 37 = 1 mod 4,  branchS 25641 1148 = 1,  f/2 = 164. -/
theorem no_srglike_1148_666_379_396 (A : Matrix (Fin 1148) (Fin 1148) ℤ)
    (h : SRGLike 1148 666 379 396 A) : False := by
  refine branchD_core h (-27) 10 328 819 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨(-14), by norm_num⟩ ⟨12820, by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 37^1 and 37 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 37) (a := 1)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 25641 1148 = 1,  f/2 = 164
    have hnorm : (((-27) - 666) * ((-27) - 10) : ℤ).natAbs = 25641 := by norm_num
    rw [hnorm]
    have hpf : (25641 : ℕ).primeFactors = {3, 7, 11, 37} := by
      have hc : (25641 : ℕ) = 3 * (3 * (7 * (11 * (37)))) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({3, 7, 11, 37} : Finset ℕ).filter (fun p => p % 4 = 3)) = {3, 7, 11} := by decide
    have hv : (1148 : ℕ) = 2 * (2 * (7 * (41))) := by norm_num
    have hfact : (1148 : ℕ).factorization = Finsupp.single 2 1 + (Finsupp.single 2 1 + (Finsupp.single 7 1 + (Finsupp.single 41 1))) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf3 : (1148 : ℕ).factorization 3 = 0 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hf7 : (1148 : ℕ).factorization 7 = 1 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hf11 : (1148 : ℕ).factorization 11 = 0 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 25641 1148 = 1 := by
      unfold branchS
      rw [hpf, hfilter]
      rw [show ({3, 7, 11} : Finset ℕ) = insert 3 {7, 11} from rfl,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        hf3, hf7, hf11]
      try norm_num
    rw [hS, show (328 / 2 : ℕ) = 164 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 164 = 1 := by
      rw [show (164 : ℕ) = 2 * 82 from by norm_num, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

/-- (1248,1044,875,864)
    Brouwer table: complement of (1248,203,22,35).
    r = -9, s = 20, f = 896, g = 351, c1 = 30537 = 3 * (3 * (3 * (3 * (13 * (29))))),
    |r-s| = 29^1 with 29 = 1 mod 4,  branchS 30537 1248 = 1,  f/2 = 448. -/
theorem no_srglike_1248_1044_875_864 (A : Matrix (Fin 1248) (Fin 1248) ℤ)
    (h : SRGLike 1248 1044 875 864 A) : False := by
  refine branchD_core h (-9) 20 896 351 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨(-5), by norm_num⟩ ⟨15268, by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_
  · -- (P8): |r - s| = 29^1 and 29 ≡ 1 (mod 4)
    exact hp3_of_rs (no3_dvd_of_primePow (q := 29) (a := 1)
      (by norm_num) (by norm_num) (by norm_num))
  · -- branchS 30537 1248 = 1,  f/2 = 448
    have hnorm : (((-9) - 1044) * ((-9) - 20) : ℤ).natAbs = 30537 := by norm_num
    rw [hnorm]
    have hpf : (30537 : ℕ).primeFactors = {3, 13, 29} := by
      have hc : (30537 : ℕ) = 3 * (3 * (3 * (3 * (13 * (29))))) := by norm_num
      rw [hc, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      decide
    have hfilter : (({3, 13, 29} : Finset ℕ).filter (fun p => p % 4 = 3)) = {3} := by decide
    have hv : (1248 : ℕ) = 2 * (2 * (2 * (2 * (2 * (3 * (13)))))) := by norm_num
    have hfact : (1248 : ℕ).factorization = Finsupp.single 2 1 + (Finsupp.single 2 1 + (Finsupp.single 2 1 + (Finsupp.single 2 1 + (Finsupp.single 2 1 + (Finsupp.single 3 1 + (Finsupp.single 13 1)))))) := by
      rw [hv, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num),
        Nat.Prime.factorization (by norm_num)]
    have hf3 : (1248 : ℕ).factorization 3 = 1 := by
      rw [hfact]
      simp [Finsupp.add_apply, Finsupp.single_apply]
    have hS : branchS 30537 1248 = 1 := by
      unfold branchS
      rw [hpf, hfilter, Finset.sum_singleton, hf3]
      try norm_num
    rw [hS, show (896 / 2 : ℕ) = 448 from by norm_num]
    intro hcontra
    have hh : ((-1 : ZMod 4)) ^ 448 = 1 := by
      rw [show (448 : ℕ) = 2 * 224 from by norm_num, pow_mul,
        show ((-1 : ZMod 4)) ^ 2 = 1 from by decide, one_pow]
    rw [hh] at hcontra
    exact absurd hcontra (by decide)

end SRGObstruction
