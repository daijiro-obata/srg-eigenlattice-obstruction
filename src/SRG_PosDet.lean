/-
Positive definite (symmetric, over ℚ) implies positive determinant.
Schur-pivot induction on the last diagonal entry; block-structured computation.
-/
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Matrix

namespace SRGObstruction

private lemma pointwise_symm {ι : Type*} {M : Matrix ι ι ℚ} (h : M.IsSymm) (a b : ι) :
    M b a = M a b := by
  have := congrFun (congrFun h a) b
  simpa [Matrix.transpose_apply] using this

theorem det_pos_of_posdef :
    ∀ n : ℕ, ∀ G : Matrix (Fin n) (Fin n) ℚ, G.IsSymm →
      (∀ x : Fin n → ℚ, x ≠ 0 → 0 < x ⬝ᵥ G.mulVec x) → 0 < G.det := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro G hsym hpd
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Matrix.det_isEmpty]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    set E : (Fin m ⊕ Fin 1) ≃ Fin (m + 1) := finSumFinEquiv with hE
    set H : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℚ := G.submatrix E E with hH
    have hdetH : H.det = G.det := Matrix.det_submatrix_equiv_self E G
    have hsymH : H.IsSymm := hsym.submatrix E
    have hpdH : ∀ z : (Fin m ⊕ Fin 1) → ℚ, z ≠ 0 → 0 < z ⬝ᵥ H.mulVec z := by
      intro z hz
      have hquad : z ⬝ᵥ H.mulVec z
          = (fun i => z (E.symm i)) ⬝ᵥ G.mulVec (fun i => z (E.symm i)) := by
        simp only [hH, dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
        refine Fintype.sum_equiv E _ _ fun a => ?_
        simp only [Equiv.symm_apply_apply]
        congr 1
        refine Fintype.sum_equiv E _ _ fun b => ?_
        simp only [Equiv.symm_apply_apply]
      have hne : (fun i => z (E.symm i)) ≠ 0 := by
        obtain ⟨c, hc⟩ := Function.ne_iff.mp hz
        refine Function.ne_iff.mpr ⟨E c, ?_⟩
        simpa using hc
      rw [hquad]
      exact hpd _ hne
    have hq0 : 0 < H (Sum.inr 0) (Sum.inr 0) := by
      have hsne : (Pi.single (Sum.inr 0) (1 : ℚ) : (Fin m ⊕ Fin 1) → ℚ) ≠ 0 := by
        intro h0
        have := congrFun h0 (Sum.inr 0)
        simp at this
      have h1 := hpdH (Pi.single (Sum.inr 0) 1) hsne
      have h2 : (Pi.single (Sum.inr 0) (1 : ℚ)) ⬝ᵥ H.mulVec (Pi.single (Sum.inr 0) 1)
          = H (Sum.inr 0) (Sum.inr 0) := by
        rw [Matrix.mulVec_single, single_dotProduct]
        simp
      rwa [h2] at h1
    have hQdet : (H.toBlocks₂₂).det = H (Sum.inr 0) (Sum.inr 0) := by
      rw [Matrix.det_fin_one]
      rfl
    have hQunit : IsUnit (H.toBlocks₂₂).det := by
      rw [hQdet]
      exact isUnit_iff_ne_zero.mpr hq0.ne'
    haveI : Invertible (H.toBlocks₂₂) := (H.toBlocks₂₂).invertibleOfIsUnitDet hQunit
    have hQinv : ⅟(H.toBlocks₂₂) = Matrix.of (fun _ _ => (H (Sum.inr 0) (Sum.inr 0))⁻¹) := by
      apply invOf_eq_right_inv
      ext a b
      have ha : a = 0 := Subsingleton.elim a 0
      have hb : b = 0 := Subsingleton.elim b 0
      subst ha; subst hb
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply_eq]
      exact mul_inv_cancel₀ hq0.ne'
    have hHblocks : H = Matrix.fromBlocks H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₁ H.toBlocks₂₂ :=
      (Matrix.fromBlocks_toBlocks H).symm
    have hdetHS : H.det = (H.toBlocks₂₂).det
        * (H.toBlocks₁₁ - H.toBlocks₁₂ * ⅟(H.toBlocks₂₂) * H.toBlocks₂₁).det := by
      conv_lhs => rw [hHblocks]
      exact Matrix.det_fromBlocks₂₂ _ _ _ _
    -- dot product splits over the sum type
    have hdotsplit : ∀ (x₁ y₁ : Fin m → ℚ) (x₂ y₂ : Fin 1 → ℚ),
        (Sum.elim x₁ x₂ : (Fin m ⊕ Fin 1) → ℚ) ⬝ᵥ Sum.elim y₁ y₂ = x₁ ⬝ᵥ y₁ + x₂ ⬝ᵥ y₂ := by
      intro x₁ y₁ x₂ y₂
      simp [dotProduct, Fintype.sum_sum_type]
    -- pieces of the block quadratic form
    have hpdS : ∀ y : Fin m → ℚ, y ≠ 0 →
        0 < y ⬝ᵥ (H.toBlocks₁₁ - H.toBlocks₁₂ * ⅟(H.toBlocks₂₂) * H.toBlocks₂₁).mulVec y := by
      intro y hy
      have hW : ∀ c : Fin 1, (H.toBlocks₂₁).mulVec y c
          = ∑ b, H (Sum.inr 0) (Sum.inl b) * y b := by
        intro c
        have hc : c = 0 := Subsingleton.elim c 0
        subst hc
        rfl
      -- the K-quadratic form
      have hKmv : (H.toBlocks₁₂ * ⅟(H.toBlocks₂₂) * H.toBlocks₂₁).mulVec y
          = fun a => H (Sum.inl a) (Sum.inr 0) * ((H (Sum.inr 0) (Sum.inr 0))⁻¹
            * (∑ b, H (Sum.inr 0) (Sum.inl b) * y b)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        funext a
        rw [hQinv]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
          Matrix.toBlocks₁₂, Matrix.toBlocks₂₁]
      have hKquad : y ⬝ᵥ (H.toBlocks₁₂ * ⅟(H.toBlocks₂₂) * H.toBlocks₂₁).mulVec y
          = (∑ a, H (Sum.inl a) (Sum.inr 0) * y a) * ((H (Sum.inr 0) (Sum.inr 0))⁻¹
            * (∑ b, H (Sum.inr 0) (Sum.inl b) * y b)) := by
        rw [hKmv]
        simp only [dotProduct]
        calc (∑ a, y a * (H (Sum.inl a) (Sum.inr 0) * ((H (Sum.inr 0) (Sum.inr 0))⁻¹
              * (∑ b, H (Sum.inr 0) (Sum.inl b) * y b))))
            = ∑ a, (H (Sum.inl a) (Sum.inr 0) * y a) * ((H (Sum.inr 0) (Sum.inr 0))⁻¹
              * (∑ b, H (Sum.inr 0) (Sum.inl b) * y b)) :=
              Finset.sum_congr rfl fun a _ => by ring
        _ = _ := (Finset.sum_mul _ _ _).symm
      -- the extension vector
      set t : ℚ := -((∑ b, H (Sum.inr 0) (Sum.inl b) * y b)
        * (H (Sum.inr 0) (Sum.inr 0))⁻¹) with ht
      have hz0 : (Sum.elim y (fun _ => t) : (Fin m ⊕ Fin 1) → ℚ) ≠ 0 := by
        obtain ⟨a, ha⟩ := Function.ne_iff.mp hy
        refine Function.ne_iff.mpr ⟨Sum.inl a, ?_⟩
        simpa using ha
      have hpos := hpdH _ hz0
      -- block expansion of the H-quadratic form at the extension
      have hexp : (Sum.elim y (fun _ => t) : (Fin m ⊕ Fin 1) → ℚ) ⬝ᵥ
          H.mulVec (Sum.elim y (fun _ => t))
          = y ⬝ᵥ (H.toBlocks₁₁).mulVec y
            + (∑ a, H (Sum.inl a) (Sum.inr 0) * y a) * t
            + (t * (∑ b, H (Sum.inr 0) (Sum.inl b) * y b)
              + t * (H (Sum.inr 0) (Sum.inr 0) * t)) := by
        conv_lhs => rw [hHblocks, Matrix.fromBlocks_mulVec]
        rw [hdotsplit]
        simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
        congr 1
        · -- top part: y ⬝ᵥ (P *ᵥ y + Bc *ᵥ t̄)
          rw [dotProduct_add]
          congr 1
          have hBt : (H.toBlocks₁₂).mulVec (fun _ => t) = fun a => H (Sum.inl a) (Sum.inr 0) * t := by
            funext a
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
            rfl
          rw [hBt]
          simp only [dotProduct]
          calc (∑ a, y a * (H (Sum.inl a) (Sum.inr 0) * t))
              = ∑ a, (H (Sum.inl a) (Sum.inr 0) * y a) * t :=
                Finset.sum_congr rfl fun a _ => by ring
          _ = _ := (Finset.sum_mul _ _ _).symm
        · -- bottom part: t̄ ⬝ᵥ (Cc *ᵥ y + Q *ᵥ t̄)
          rw [dotProduct_add]
          congr 1
          · simp only [dotProduct, Fin.sum_univ_one]
            rw [hW 0]
          · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.toBlocks₂₂,
              Matrix.of_apply]
      -- the two cross sums agree by symmetry
      have hcross : (∑ a, H (Sum.inl a) (Sum.inr 0) * y a)
          = (∑ b, H (Sum.inr 0) (Sum.inl b) * y b) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [pointwise_symm hsymH (Sum.inl a) (Sum.inr 0)]
      -- conclude: the S-quadratic form equals the H-form at the extension
      have hval : y ⬝ᵥ (H.toBlocks₁₁ - H.toBlocks₁₂ * ⅟(H.toBlocks₂₂) * H.toBlocks₂₁).mulVec y
          = (Sum.elim y (fun _ => t) : (Fin m ⊕ Fin 1) → ℚ) ⬝ᵥ
            H.mulVec (Sum.elim y (fun _ => t)) := by
        rw [hexp, Matrix.sub_mulVec, dotProduct_sub, hKquad, hcross, ht]
        field_simp
        ring
      rw [hval]
      exact hpos
    -- symmetry of the Schur complement
    have hSsymm : (H.toBlocks₁₁ - H.toBlocks₁₂ * ⅟(H.toBlocks₂₂) * H.toBlocks₂₁).IsSymm := by
      show _ᵀ = _
      have hPt : (H.toBlocks₁₁)ᵀ = H.toBlocks₁₁ := by
        ext a b
        simp only [Matrix.transpose_apply]
        exact pointwise_symm hsymH (Sum.inl a) (Sum.inl b)
      have hBt : (H.toBlocks₁₂)ᵀ = H.toBlocks₂₁ := by
        ext c b
        simp only [Matrix.transpose_apply]
        exact pointwise_symm hsymH (Sum.inr c) (Sum.inl b)
      have hCt : (H.toBlocks₂₁)ᵀ = H.toBlocks₁₂ := by
        rw [← hBt, Matrix.transpose_transpose]
      have hiQ : (⅟(H.toBlocks₂₂))ᵀ = ⅟(H.toBlocks₂₂) := by
        rw [hQinv]
        ext a b
        have ha : a = 0 := Subsingleton.elim a 0
        have hb : b = 0 := Subsingleton.elim b 0
        subst ha; subst hb
        rfl
      rw [Matrix.transpose_sub, hPt, Matrix.transpose_mul, Matrix.transpose_mul,
        hiQ, hBt, hCt, Matrix.mul_assoc]
    have hSdet := IH m (by omega)
      (H.toBlocks₁₁ - H.toBlocks₁₂ * ⅟(H.toBlocks₂₂) * H.toBlocks₂₁) hSsymm hpdS
    rw [← hdetH, hdetHS, hQdet]
    exact mul_pos hq0 hSdet

end SRGObstruction
