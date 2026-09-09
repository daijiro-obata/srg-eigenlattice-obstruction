/-
Glue lemmas for the final assembly (L7): eigen-shift, applied Gram facts,
divisibility bridges, and multiplicity pinning.
-/
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.LinearCombination
import SRG_ModP
import SRG_Count
import SRG_PosDet

open Matrix

namespace SRGObstruction

variable {v : ℕ} {A : Matrix (Fin v) (Fin v) ℤ}

/-- If the columns of `B` are `θ`-eigenvectors then `(A - c·1) B = (θ - c) • B`. -/
lemma shift_mul {θ c : ℤ} {n : ℕ} {B : Matrix (Fin v) (Fin n) ℤ}
    (hB : (A - θ • 1) * B = 0) : (A - c • 1) * B = (θ - c) • B := by
  have hAB : A * B = θ • B := by
    have h1 := hB
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_zero] at h1
    exact h1
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hAB, ← sub_smul]

/-- `A - c·1` is symmetric when `A` is. -/
lemma sub_smul_one_transpose (hsym : Aᵀ = A) (c : ℤ) :
    (A - c • (1 : Matrix (Fin v) (Fin v) ℤ))ᵀ = A - c • 1 := by
  rw [Matrix.transpose_sub, hsym, Matrix.transpose_smul, Matrix.transpose_one]

/-- The N-matrix `(A - k·1)(A - s·1)` is symmetric. -/
lemma nmatrix_symm (hsym : Aᵀ = A) (k s : ℤ) :
    ((A - k • 1) * (A - s • (1 : Matrix (Fin v) (Fin v) ℤ)))ᵀ
      = (A - k • 1) * (A - s • 1) := by
  rw [Matrix.transpose_mul, sub_smul_one_transpose hsym, sub_smul_one_transpose hsym,
    sub_smul_one_mul_comm]

/-- Gram determinant is nonzero (choose a large prime not dividing `c`). -/
lemma gram_det_ne_zero {n : ℕ}
    (M N : Matrix (Fin v) (Fin v) ℤ) (B : Matrix (Fin v) (Fin n) ℤ) (c : ℤ)
    (hNsymm : Nᵀ = N) (hMN : M * N = 0) (hNB : N * B = c • B) (hMB : M * B = 0)
    (hspan : ∀ w : Fin v → ℤ, M.mulVec w = 0 → ∃ u : Fin n → ℤ, B.mulVec u = w)
    (hinj : ∀ u : Fin n → ℤ, B.mulVec u = 0 → u = 0)
    (hc : c ≠ 0) :
    (Bᵀ * B).det ≠ 0 := by
  obtain ⟨p, hple, hpp⟩ := Nat.exists_infinite_primes (c.natAbs + 1)
  haveI := Fact.mk hpp
  have hpc : ¬ (p : ℤ) ∣ c := by
    intro hd
    have h1 : p ∣ c.natAbs := by
      rw [← Int.natAbs_natCast p]
      exact Int.natAbs_dvd_natAbs.mpr hd
    have h2 : p ≤ c.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hc) h1
    omega
  have h3 := gram_det_not_dvd p M N B c hNsymm hMN hNB hMB hspan hinj hpc
  intro h0
  rw [h0] at h3
  exact h3 (dvd_zero _)

/-- Positivity of a nonzero integer Gram determinant. -/
lemma gram_det_pos {n : ℕ} (B : Matrix (Fin v) (Fin n) ℤ)
    (hd : (Bᵀ * B).det ≠ 0) : 0 < (Bᵀ * B).det := by
  classical
  set f := Int.castRingHom ℚ with hf
  set BQ : Matrix (Fin v) (Fin n) ℚ := B.map ⇑f with hBQ
  have hGQ : (Bᵀ * B).map ⇑f = BQᵀ * BQ := by
    rw [Matrix.map_mul, hBQ, Matrix.transpose_map]
  have hdetQ : (BQᵀ * BQ).det = f ((Bᵀ * B).det) := by
    rw [← hGQ]
    exact (RingHom.map_det f (Bᵀ * B)).symm
  have hdQ : (BQᵀ * BQ).det ≠ 0 := by
    rw [hdetQ]
    simpa [hf] using hd
  haveI : Invertible (BQᵀ * BQ) := (BQᵀ * BQ).invertibleOfIsUnitDet
    (isUnit_iff_ne_zero.mpr hdQ)
  have hquad : ∀ x : Fin n → ℚ, x ⬝ᵥ (BQᵀ * BQ).mulVec x = (BQ.mulVec x) ⬝ᵥ (BQ.mulVec x) := by
    intro x
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose]
  have hpd : ∀ x : Fin n → ℚ, x ≠ 0 → 0 < x ⬝ᵥ (BQᵀ * BQ).mulVec x := by
    intro x hx
    rw [hquad]
    have hBx : BQ.mulVec x ≠ 0 := by
      intro h0
      apply hx
      have h1 : (BQᵀ * BQ).mulVec x = 0 := by
        rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
      have h2 : x = (⅟(BQᵀ * BQ)).mulVec ((BQᵀ * BQ).mulVec x) := by
        rw [Matrix.mulVec_mulVec, invOf_mul_self, Matrix.one_mulVec]
      rw [h1, Matrix.mulVec_zero] at h2
      exact h2
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hBx
    refine Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, ?_⟩
    simpa using mul_self_pos.mpr hi
  have hsymQ : (BQᵀ * BQ).IsSymm := by
    show _ᵀ = _
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hpos := det_pos_of_posdef n (BQᵀ * BQ) hsymQ hpd
  rw [hdetQ] at hpos
  have : (0 : ℚ) < (((Bᵀ * B).det : ℤ) : ℚ) := by simpa [hf] using hpos
  exact_mod_cast this

/-- Pinning the multiplicities from the linear system. -/
lemma pin_multiplicities {n₁ n₂ f g : ℕ} {k r s : ℤ} (hrs : r ≠ s)
    (h1 : (n₁ : ℤ) + n₂ = (f : ℤ) + g)
    (h2 : k + (n₁ : ℤ) * r + (n₂ : ℤ) * s = 0)
    (h3 : k + (f : ℤ) * r + (g : ℤ) * s = 0) :
    n₁ = f ∧ n₂ = g := by
  have h4 : (r - s) * ((n₁ : ℤ) - f) = 0 := by
    linear_combination h2 - h3 - s * h1
  have h5 : (n₁ : ℤ) - f = 0 :=
    (mul_eq_zero.mp h4).resolve_left (sub_ne_zero.mpr hrs)
  have h6 : (n₁ : ℤ) = f := by linarith
  have h7 : (n₂ : ℤ) = g := by linarith
  exact ⟨Nat.cast_injective h6, Nat.cast_injective h7⟩

/-- Divisibility bridge: `(p : ℤ) ∣ D ↔ p ∣ D.natAbs`. -/
lemma int_dvd_iff_natAbs {p : ℕ} {D : ℤ} : (p : ℤ) ∣ D ↔ p ∣ D.natAbs := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]

end SRGObstruction
