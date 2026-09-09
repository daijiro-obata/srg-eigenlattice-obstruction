/-
L1 (part D): the trace identity `k + n₁·r + n₂·s = 0` via conjugation over ℚ.
-/
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import SRG_Count

open Matrix

namespace SRGObstruction

variable {v : ℕ} {A : Matrix (Fin v) (Fin v) ℤ}

/-- Each column of the stack is an eigenvector. -/
lemma stack_col_eig {k l mu : ℤ} (h : SRGLike v k l mu A) {r s : ℤ}
    {n₁ n₂ : ℕ} {B₁ : Matrix (Fin v) (Fin n₁) ℤ} {B₂ : Matrix (Fin v) (Fin n₂) ℤ}
    (hB₁ : (A - r • 1) * B₁ = 0) (hB₂ : (A - s • 1) * B₂ = 0)
    (c : Fin 1 ⊕ (Fin n₁ ⊕ Fin n₂)) :
    A.mulVec (fun i => stackC B₁ B₂ i c)
      = (Sum.elim (fun _ => k) (Sum.elim (fun _ => r) (fun _ => s)) c)
        • (fun i => stackC B₁ B₂ i c) := by
  rcases c with z | c
  · simpa [stackC] using one_eigvec h
  · rcases c with a | b
    · simpa [stackC] using eig_of_ker_col hB₁ a
    · simpa [stackC] using eig_of_ker_col hB₂ b

/-- Conjugation identity: `A · C = C · D` for the reindexed square stack. -/
lemma stack_conj {k l mu : ℤ} (h : SRGLike v k l mu A) {r s : ℤ}
    {n₁ n₂ : ℕ} {B₁ : Matrix (Fin v) (Fin n₁) ℤ} {B₂ : Matrix (Fin v) (Fin n₂) ℤ}
    (hB₁ : (A - r • 1) * B₁ = 0) (hB₂ : (A - s • 1) * B₂ = 0)
    (E : (Fin 1 ⊕ (Fin n₁ ⊕ Fin n₂)) ≃ Fin v) :
    A * ((stackC B₁ B₂).submatrix id ⇑E.symm)
      = ((stackC B₁ B₂).submatrix id ⇑E.symm)
        * Matrix.diagonal (fun j =>
            Sum.elim (fun _ => k) (Sum.elim (fun _ => r) (fun _ => s)) (E.symm j)) := by
  ext i j
  rw [Matrix.mul_diagonal]
  have h1 := congrFun (stack_col_eig h hB₁ hB₂ (E.symm j)) i
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  have h2 : (A * (stackC B₁ B₂).submatrix id ⇑E.symm) i j
      = A.mulVec (fun i' => stackC B₁ B₂ i' (E.symm j)) i := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  rw [h2, h1, Matrix.submatrix_apply, id]
  ring

/-- The Gram of the square stack. -/
lemma stack_sq_gram {k l mu : ℤ} (h : SRGLike v k l mu A) {r s : ℤ}
    (hkr : k ≠ r) (hks : k ≠ s) (hrs : r ≠ s)
    {n₁ n₂ : ℕ} {B₁ : Matrix (Fin v) (Fin n₁) ℤ} {B₂ : Matrix (Fin v) (Fin n₂) ℤ}
    (hB₁ : (A - r • 1) * B₁ = 0) (hB₂ : (A - s • 1) * B₂ = 0) :
    (stackC B₁ B₂)ᵀ * stackC B₁ B₂
      = Matrix.fromBlocks (Matrix.of fun _ _ => (v : ℤ)) 0 0
          (Matrix.fromBlocks (B₁ᵀ * B₁) 0 0 (B₂ᵀ * B₂)) := by
  have hone₁ : ∀ a : Fin n₁, (∑ i, B₁ i a) = 0 := col_sum_zero h hkr hB₁
  have hone₂ : ∀ b : Fin n₂, (∑ i, B₂ i b) = 0 := col_sum_zero h hks hB₂
  have hcross : ∀ (a : Fin n₁) (b : Fin n₂), (∑ i, B₁ i a * B₂ i b) = 0 :=
    cols_orthogonal h.symm hrs hB₁ hB₂
  ext a b
  rcases a with a | a
  · rcases b with b | b
    · simp [stackC, Matrix.mul_apply, Matrix.transpose_apply, Finset.card_univ]
    · rcases b with b | b
      · simpa [stackC, Matrix.mul_apply, Matrix.transpose_apply] using hone₁ b
      · simpa [stackC, Matrix.mul_apply, Matrix.transpose_apply] using hone₂ b
  · rcases a with a | a
    · rcases b with b | b
      · simpa [stackC, Matrix.mul_apply, Matrix.transpose_apply] using hone₁ a
      · rcases b with b | b
        · simp [stackC, Matrix.mul_apply, Matrix.transpose_apply]
        · simpa [stackC, Matrix.mul_apply, Matrix.transpose_apply] using hcross a b
    · rcases b with b | b
      · simpa [stackC, Matrix.mul_apply, Matrix.transpose_apply] using hone₂ a
      · rcases b with b | b
        · simpa [stackC, Matrix.mul_apply, Matrix.transpose_apply, mul_comm] using hcross b a
        · simp [stackC, Matrix.mul_apply, Matrix.transpose_apply]

/-- Part D: the trace identity. -/
theorem trace_identity {k l mu : ℤ} (h : SRGLike v k l mu A) {r s : ℤ}
    (hkr : k ≠ r) (hks : k ≠ s) (hrs : r ≠ s)
    {n₁ n₂ : ℕ} {B₁ : Matrix (Fin v) (Fin n₁) ℤ} {B₂ : Matrix (Fin v) (Fin n₂) ℤ}
    (hB₁ : (A - r • 1) * B₁ = 0) (hB₂ : (A - s • 1) * B₂ = 0)
    (hG₁ : (B₁ᵀ * B₁).det ≠ 0) (hG₂ : (B₂ᵀ * B₂).det ≠ 0)
    (hcard : 1 + (n₁ + n₂) = v) :
    k + (n₁ : ℤ) * r + (n₂ : ℤ) * s = 0 := by
  classical
  have hv : 0 < v := by omega
  set E : (Fin 1 ⊕ (Fin n₁ ⊕ Fin n₂)) ≃ Fin v :=
    Fintype.equivFinOfCardEq (by simpa [Fintype.card_sum] using hcard) with hE
  set Csq : Matrix (Fin v) (Fin v) ℤ := (stackC B₁ B₂).submatrix id ⇑E.symm with hCsq
  -- determinant of the square stack is nonzero
  have hCtC := stack_sq_gram h hkr hks hrs hB₁ hB₂
  have hgram : Csqᵀ * Csq = ((stackC B₁ B₂)ᵀ * stackC B₁ B₂).submatrix ⇑E.symm ⇑E.symm := by
    ext a b
    simp only [hCsq, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id]
  have hdet1 : Csq.det * Csq.det = (v : ℤ) * (B₁ᵀ * B₁).det * (B₂ᵀ * B₂).det := by
    have e1 : Csq.det * Csq.det = (Csqᵀ * Csq).det := by
      rw [Matrix.det_mul, Matrix.det_transpose]
    rw [e1, hgram, Matrix.det_submatrix_equiv_self E.symm, hCtC,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁]
    have hv1 : (Matrix.of fun _ _ => (v : ℤ) : Matrix (Fin 1) (Fin 1) ℤ).det = v := by simp
    rw [hv1]
    ring
  have hvZ : (v : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hv.ne'
  have hCsqdet : Csq.det ≠ 0 := by
    intro h0
    have := hdet1
    rw [h0, mul_zero] at this
    exact (mul_ne_zero (mul_ne_zero hvZ hG₁) hG₂) this.symm
  -- move to ℚ
  set f := Int.castRingHom ℚ with hf
  set AQ : Matrix (Fin v) (Fin v) ℚ := A.map ⇑f with hAQ
  set CQ : Matrix (Fin v) (Fin v) ℚ := Csq.map ⇑f with hCQ
  set dg : Fin v → ℤ := fun j =>
    Sum.elim (fun _ => k) (Sum.elim (fun _ => r) (fun _ => s)) (E.symm j) with hdg
  have hconj : AQ * CQ = CQ * Matrix.diagonal (fun j => ((dg j : ℤ) : ℚ)) := by
    have hint := stack_conj h hB₁ hB₂ E
    have := congrArg (fun M : Matrix (Fin v) (Fin v) ℤ => M.map ⇑f) hint
    simpa [Matrix.map_mul, Matrix.diagonal_map, hAQ, hCQ, hCsq, hdg] using this
  have hdetQ : CQ.det ≠ 0 := by
    have hmd : CQ.det = f Csq.det := by
      rw [hCQ]
      exact (RingHom.map_det f Csq).symm
    rw [hmd]
    simpa [hf] using hCsqdet
  haveI : Invertible CQ := CQ.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hdetQ)
  have hAconj : AQ = CQ * Matrix.diagonal (fun j => ((dg j : ℤ) : ℚ)) * ⅟CQ := by
    calc AQ = AQ * (CQ * ⅟CQ) := by rw [mul_invOf_self, mul_one]
    _ = (AQ * CQ) * ⅟CQ := by rw [mul_assoc]
    _ = CQ * Matrix.diagonal (fun j => ((dg j : ℤ) : ℚ)) * ⅟CQ := by rw [hconj]
  have htr0 : AQ.trace = 0 := by
    simp [Matrix.trace, Matrix.diag, hAQ, Matrix.map_apply, h.diag]
  have htrD : AQ.trace = (k : ℚ) + (n₁ : ℚ) * (r : ℚ) + (n₂ : ℚ) * (s : ℚ) := by
    rw [hAconj, Matrix.trace_mul_comm, ← mul_assoc, invOf_mul_self, one_mul,
      Matrix.trace_diagonal]
    have hsum1 : ∑ j, ((dg j : ℤ) : ℚ)
        = ∑ c : Fin 1 ⊕ (Fin n₁ ⊕ Fin n₂), ((Sum.elim (fun _ => k)
          (Sum.elim (fun _ => r) (fun _ => s)) c : ℤ) : ℚ) := by
      rw [hdg]
      exact Equiv.sum_comp E.symm (fun c => ((Sum.elim (fun _ => k)
        (Sum.elim (fun _ => r) (fun _ => s)) c : ℤ) : ℚ))
    rw [hsum1]
    simp only [Fintype.sum_sum_type]
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [htr0] at htrD
  have := htrD.symm
  exact_mod_cast this

end SRGObstruction
