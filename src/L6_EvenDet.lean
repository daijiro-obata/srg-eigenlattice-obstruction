/-
L6: Determinant congruence for even symmetric matrices (Schur pivot over ZMod 4).
Main result: an integer symmetric matrix with even diagonal and odd determinant
has even size n and determinant ≡ (-1)^(n/2) (mod 4).
-/
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric

open Matrix

namespace SRGObstruction

/-! ### Finite arithmetic of `ZMod 4` -/

private lemma z4_unit_sq (u b : ZMod 4) (h : u * b = 1) : u * u = 1 :=
  (by decide : ∀ u b : ZMod 4, u * b = 1 → u * u = 1) u b h

private lemma z4_even_mul_even (a b : ZMod 4) (ha : 2 ∣ a) (hb : 2 ∣ b) : a * b = 0 := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  rw [hx, hy]
  exact (by decide : ∀ x y : ZMod 4, (2 * x) * (2 * y) = 0) x y

private lemma z4_not_unit_even (x : ZMod 4) (h : ¬ ∃ b, x * b = 1) : 2 ∣ x := by
  obtain ⟨c, hc⟩ := (by decide : ∀ y : ZMod 4, (¬ ∃ b, y * b = 1) → ∃ c, y = 2 * c) x h
  exact ⟨c, hc⟩

private lemma z4_odd_unit (t : ZMod 4) : ∃ b, (2 * t + 1) * b = 1 :=
  (by decide : ∀ t : ZMod 4, ∃ b, (2 * t + 1) * b = 1) t

private lemma z4_one_not_two_mul (w : ZMod 4) : ¬ (1 : ZMod 4) = 2 * w :=
  (by decide : ∀ w : ZMod 4, ¬ (1 : ZMod 4) = 2 * w) w

/-! ### All entries even ⟹ determinant even -/

private lemma det_two_dvd_of_all {n : ℕ} (hn : 0 < n)
    (G : Matrix (Fin n) (Fin n) (ZMod 4)) (h : ∀ i j, 2 ∣ G i j) :
    2 ∣ G.det := by
  classical
  rw [Matrix.det_apply]
  refine Finset.dvd_sum ?_
  intro σ _
  have hfac : 2 ∣ ∏ i, G (σ i) i := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
    exact Dvd.dvd.mul_right (h _ _) _
  rcases hfac with ⟨c, hc⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
  · rw [h1, hc, one_smul]
    exact ⟨c, rfl⟩
  · have hs : ((-1 : ℤˣ) : ℤ) = -1 := by simp
    rw [h1, hc, Units.smul_def, hs, neg_one_zsmul]
    exact dvd_neg.mpr ⟨c, rfl⟩

/-! ### Existence of a unit pivot off the diagonal -/

private lemma exists_offdiag_unit {n : ℕ} (hn : 0 < n)
    (G : Matrix (Fin n) (Fin n) (ZMod 4))
    (hdiag : ∀ i, 2 ∣ G i i) (hdet : IsUnit G.det) :
    ∃ i j, i ≠ j ∧ IsUnit (G i j) := by
  by_contra hno
  push_neg at hno
  have hall : ∀ i j, 2 ∣ G i j := by
    intro i j
    by_cases hij : i = j
    · subst hij; exact hdiag i
    · refine z4_not_unit_even _ ?_
      rintro ⟨b, hb⟩
      exact hno i j hij (IsUnit.of_mul_eq_one b hb)
  obtain ⟨c, hc⟩ := det_two_dvd_of_all hn G hall
  obtain ⟨b, hb⟩ := hdet.exists_right_inv
  exact z4_one_not_two_mul (c * b) (by rw [← hb, hc]; ring)

/-! ### Pointwise symmetry helper -/

private lemma pointwise_of_isSymm {ι α : Type*} {M : Matrix ι ι α}
    (h : M.IsSymm) (a b : ι) : M b a = M a b := by
  have := congrFun (congrFun h a) b
  simpa [Matrix.transpose_apply] using this

/-! ### The main induction -/

theorem det_eq_of_symm_even :
    ∀ n : ℕ, ∀ G : Matrix (Fin n) (Fin n) (ZMod 4),
      G.IsSymm → (∀ i, 2 ∣ G i i) → IsUnit G.det →
      Even n ∧ G.det = (-1) ^ (n / 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro G hsym hdiag hdet
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨⟨0, rfl⟩, by simp [Matrix.det_isEmpty]⟩
    obtain ⟨i, j, hij, hu⟩ := exists_offdiag_unit hn G hdiag hdet
    have hn2 : 2 ≤ n := by
      have h1 : 1 < Fintype.card (Fin n) := Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
      rw [Fintype.card_fin] at h1
      omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    set a0 : Fin (m + 2) := finSumFinEquiv (Sum.inr (0 : Fin 2)) with ha0def
    set a1 : Fin (m + 2) := finSumFinEquiv (Sum.inr (1 : Fin 2)) with ha1def
    have ha01 : a0 ≠ a1 := by
      rw [ha0def, ha1def]
      simp only [finSumFinEquiv_apply_right, Fin.ext_iff, Fin.natAdd, Ne]
      simp
    set σ1 : Equiv.Perm (Fin (m + 2)) := Equiv.swap a0 i with hσ1
    set j' : Fin (m + 2) := σ1.symm j with hj'
    have hj'a0 : j' ≠ a0 := by
      intro h
      apply hij
      have h2 : σ1 j' = j := Equiv.apply_symm_apply _ _
      rw [h, hσ1, Equiv.swap_apply_left] at h2
      exact h2
    set σ2 : Equiv.Perm (Fin (m + 2)) := Equiv.swap a1 j' with hσ2
    set e : Equiv.Perm (Fin (m + 2)) := σ2.trans σ1 with he
    have hea0 : e a0 = i := by
      have h20 : σ2 a0 = a0 := by
        rw [hσ2]
        exact Equiv.swap_apply_of_ne_of_ne ha01 (Ne.symm hj'a0)
      rw [he]
      simp only [Equiv.trans_apply]
      rw [h20, hσ1, Equiv.swap_apply_left]
    have hea1 : e a1 = j := by
      have h21 : σ2 a1 = j' := by rw [hσ2]; exact Equiv.swap_apply_left _ _
      rw [he]
      simp only [Equiv.trans_apply]
      rw [h21, hj', Equiv.apply_symm_apply]
    set E : (Fin m ⊕ Fin 2) ≃ Fin (m + 2) := finSumFinEquiv.trans e with hE
    have hEr0 : E (Sum.inr 0) = i := by
      rw [hE]
      simp only [Equiv.trans_apply]
      rw [← ha0def, hea0]
    have hEr1 : E (Sum.inr 1) = j := by
      rw [hE]
      simp only [Equiv.trans_apply]
      rw [← ha1def, hea1]
    set H : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) (ZMod 4) := G.submatrix E E with hH
    have hdetH : H.det = G.det := Matrix.det_submatrix_equiv_self E G
    have hsymH : H.IsSymm := hsym.submatrix E
    have hdiagH : ∀ a, 2 ∣ H a a := fun a => hdiag (E a)
    set P := H.toBlocks₁₁ with hP
    set B := H.toBlocks₁₂ with hB
    set C := H.toBlocks₂₁ with hC
    set Q := H.toBlocks₂₂ with hQ
    have hHblocks : H = Matrix.fromBlocks P B C Q := (Matrix.fromBlocks_toBlocks H).symm
    have hQ01 : Q 0 1 = G i j := by
      show H (Sum.inr 0) (Sum.inr 1) = G i j
      rw [hH]
      simp only [Matrix.submatrix_apply]
      rw [hEr0, hEr1]
    have hQ10 : Q 1 0 = Q 0 1 :=
      pointwise_of_isSymm hsymH (Sum.inr 0) (Sum.inr 1)
    have hQd : ∀ p : Fin 2, 2 ∣ Q p p := fun p => hdiagH (Sum.inr p)
    have hu' : IsUnit (Q 0 1) := by rw [hQ01]; exact hu
    have hQdet : Q.det = -1 := by
      rw [Matrix.det_fin_two]
      rw [z4_even_mul_even (Q 0 0) (Q 1 1) (hQd 0) (hQd 1)]
      rw [hQ10, zero_sub]
      obtain ⟨b, hb⟩ := hu'.exists_right_inv
      rw [z4_unit_sq _ _ hb]
    have hQunit : IsUnit Q.det := by rw [hQdet]; exact isUnit_one.neg
    haveI : Invertible Q := Q.invertibleOfIsUnitDet hQunit
    have hQinv : ⅟Q = -Q.adjugate := by
      apply invOf_eq_right_inv
      rw [mul_neg, Matrix.mul_adjugate, hQdet]
      simp
    have hi00 : (⅟Q) 0 0 = -(Q 1 1) := by rw [hQinv]; simp [Matrix.adjugate_fin_two]
    have hi01 : (⅟Q) 0 1 = Q 0 1 := by rw [hQinv]; simp [Matrix.adjugate_fin_two]
    have hi10 : (⅟Q) 1 0 = Q 1 0 := by rw [hQinv]; simp [Matrix.adjugate_fin_two]
    have hi11 : (⅟Q) 1 1 = -(Q 0 0) := by rw [hQinv]; simp [Matrix.adjugate_fin_two]
    have hBC : ∀ (x : Fin m) (p : Fin 2), B x p = C p x := fun x p =>
      pointwise_of_isSymm hsymH (Sum.inr p) (Sum.inl x)
    have hQsymm : Qᵀ = Q := by
      ext p q
      simp only [Matrix.transpose_apply]
      exact pointwise_of_isSymm hsymH (Sum.inr p) (Sum.inr q)
    have hiQsymm : (⅟Q)ᵀ = ⅟Q := by
      rw [hQinv, Matrix.transpose_neg, Matrix.adjugate_transpose, hQsymm]
    have hBt : Bᵀ = C := by
      ext p x
      simp only [Matrix.transpose_apply]
      exact hBC x p
    have hCt : Cᵀ = B := by rw [← hBt, Matrix.transpose_transpose]
    have hPsymm : Pᵀ = P := by
      ext x y
      simp only [Matrix.transpose_apply]
      exact pointwise_of_isSymm hsymH (Sum.inl x) (Sum.inl y)
    set S := P - B * ⅟Q * C with hS
    have hdetHS : H.det = Q.det * S.det := by
      rw [hHblocks, hS]
      exact Matrix.det_fromBlocks₂₂ P B C Q
    have hSsymm : S.IsSymm := by
      show Sᵀ = S
      rw [hS, Matrix.transpose_sub, hPsymm, Matrix.transpose_mul, Matrix.transpose_mul,
        hiQsymm, hBt, hCt, Matrix.mul_assoc]
    have hSdiag : ∀ x : Fin m, 2 ∣ S x x := by
      intro x
      have hSxx : S x x = P x x - (B x 0 * (⅟Q) 0 0 * C 0 x + B x 1 * (⅟Q) 1 0 * C 0 x
          + B x 0 * (⅟Q) 0 1 * C 1 x + B x 1 * (⅟Q) 1 1 * C 1 x) := by
        rw [hS]
        simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      rw [hSxx, hi00, hi01, hi10, hi11, hQ10]
      have hc0 : C 0 x = B x 0 := (hBC x 0).symm
      have hc1 : C 1 x = B x 1 := (hBC x 1).symm
      rw [hc0, hc1]
      obtain ⟨w, hw⟩ := hdiagH (Sum.inl x)
      obtain ⟨q0, hq0⟩ := hQd 0
      obtain ⟨q1, hq1⟩ := hQd 1
      have hPx : P x x = 2 * w := hw
      rw [hPx, hq0, hq1]
      refine ⟨w + q1 * (B x 0 * B x 0) + q0 * (B x 1 * B x 1) - Q 0 1 * (B x 0 * B x 1), ?_⟩
      ring
    have hSunit : IsUnit S.det := by
      have h1 : IsUnit (Q.det * S.det) := by rw [← hdetHS, hdetH]; exact hdet
      have h2 : S.det = -(Q.det * S.det) := by rw [hQdet]; ring
      rw [h2]
      exact h1.neg
    obtain ⟨hmeven, hmdet⟩ := IH m (by omega) S hSsymm hSdiag hSunit
    constructor
    · rcases hmeven with ⟨r, hr⟩
      exact ⟨r + 1, by omega⟩
    · have hGdet : G.det = Q.det * S.det := by rw [← hdetH, hdetHS]
      rw [hGdet, hQdet, hmdet]
      have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
      rw [hdiv, pow_succ]
      ring

/-! ### Integer wrapper -/

theorem int_det_mod_four_of_symm_even_diag {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℤ) (hsym : G.IsSymm)
    (hdiag : ∀ i, 2 ∣ G i i) (hodd : Odd G.det) :
    Even n ∧ ((G.det : ZMod 4) = (-1) ^ (n / 2)) := by
  set f := Int.castRingHom (ZMod 4) with hf
  set G4 : Matrix (Fin n) (Fin n) (ZMod 4) := G.map f with hG4
  have hdet4 : G4.det = ((G.det : ℤ) : ZMod 4) := by
    rw [hG4]
    exact (RingHom.map_det f G).symm
  have hsym4 : G4.IsSymm := by
    ext a b
    simp only [hG4, Matrix.transpose_apply, Matrix.map_apply]
    exact congrArg f (pointwise_of_isSymm hsym a b)
  have hdiag4 : ∀ i, 2 ∣ G4 i i := by
    intro i
    obtain ⟨c, hc⟩ := hdiag i
    refine ⟨(c : ZMod 4), ?_⟩
    have hGi : G4 i i = ((G i i : ℤ) : ZMod 4) := by
      simp [hG4, Matrix.map_apply, hf]
    rw [hGi, hc]
    push_cast
    ring
  have hunit : IsUnit G4.det := by
    rw [hdet4]
    obtain ⟨t, ht⟩ := hodd
    have h2 : ((G.det : ℤ) : ZMod 4) = 2 * (t : ZMod 4) + 1 := by
      rw [ht]; push_cast; ring
    rw [h2]
    obtain ⟨b, hb⟩ := z4_odd_unit (t : ZMod 4)
    exact IsUnit.of_mul_eq_one b hb
  obtain ⟨hne, hd⟩ := det_eq_of_symm_even n G4 hsym4 hdiag4 hunit
  exact ⟨hne, by rw [← hdet4, hd]⟩

end SRGObstruction
