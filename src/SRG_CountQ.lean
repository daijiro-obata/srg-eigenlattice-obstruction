/-
L1 (counting, part C): lower bound `v ≤ 1 + n₁ + n₂` via ℚ-spanning.
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import SRG_Count

open Matrix

namespace SRGObstruction

variable {v : ℕ} {A : Matrix (Fin v) (Fin v) ℤ}

/-- Cast of `mulVec` entries commutes with `Int.cast`. -/
lemma cast_mulVec {m : ℕ} {ι : Type*} [Fintype ι] (M : Matrix (Fin m) ι ℤ) (g : ι → ℤ) (i : Fin m) :
    ((M.mulVec g i : ℤ) : ℚ) = (M.map (Int.cast : ℤ → ℚ)).mulVec (fun a => (g a : ℚ)) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  push_cast
  rfl

/-- Columns-combination equals `mulVec` (over ℚ). -/
lemma sum_smul_cols {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix (Fin m) ι ℚ) (g : ι → ℚ) :
    ∑ c, g c • (fun i => M i c) = M.mulVec g := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

/-- Cast of `Pi.single`. -/
lemma cast_single (j i : Fin v) :
    (((Pi.single j (1:ℤ) : Fin v → ℤ) i : ℤ) : ℚ) = (Pi.single j (1:ℚ) : Fin v → ℚ) i := by
  by_cases hij : i = j
  · subst hij; simp
  · simp [Pi.single_apply, hij]

theorem stack_card_ge {k l mu : ℤ} (h : SRGLike v k l mu A)
    {r s : ℤ} (hsum : r + s = l - mu) (hprod : r * s = mu - k)
    (hkr : k ≠ r) (hks : k ≠ s) (hrs : r ≠ s)
    {n₁ n₂ : ℕ} {B₁ : Matrix (Fin v) (Fin n₁) ℤ} {B₂ : Matrix (Fin v) (Fin n₂) ℤ}
    (hspan₁ : ∀ w : Fin v → ℤ, (A - r • 1).mulVec w = 0 → ∃ u, B₁.mulVec u = w)
    (hspan₂ : ∀ w : Fin v → ℤ, (A - s • 1).mulVec w = 0 → ∃ u, B₂.mulVec u = w) :
    v ≤ 1 + (n₁ + n₂) := by
  classical
  set D : ℤ := (k - r) * (k - s) * ((k - r) * ((k - s) * (r - s))) with hD
  have ha := sub_ne_zero.mpr hkr
  have hb := sub_ne_zero.mpr hks
  have hc := sub_ne_zero.mpr hrs
  have hD0 : D ≠ 0 :=
    mul_ne_zero (mul_ne_zero ha hb) (mul_ne_zero ha (mul_ne_zero hb hc))
  have hDQ : ((D : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD0
  set CQ : Matrix (Fin v) (Fin 1 ⊕ (Fin n₁ ⊕ Fin n₂)) ℚ :=
    (stackC B₁ B₂).map (Int.cast : ℤ → ℚ) with hCQ
  set fam : (Fin 1 ⊕ (Fin n₁ ⊕ Fin n₂)) → (Fin v → ℚ) := fun c => fun i => CQ i c with hfam
  have hspan_top : (⊤ : Submodule ℚ (Fin v → ℚ)) ≤ Submodule.span ℚ (Set.range fam) := by
    rw [← (Pi.basisFun ℚ (Fin v)).span_eq]
    refine Submodule.span_le.mpr ?_
    rintro x ⟨j, rfl⟩
    obtain ⟨aa, y, z, hdec⟩ := span_decomposition h hsum hprod hspan₁ hspan₂ (Pi.single j 1)
    have hmv : (stackC B₁ B₂).mulVec (Sum.elim (fun _ => aa) (Sum.elim y z))
        = aa • (fun _ => (1 : ℤ)) + B₁.mulVec y + B₂.mulVec z := by
      rw [stackC_mulVec]
      simp only [Sum.elim_inl, Sum.elim_inr]
    have hDsingle : (stackC B₁ B₂).mulVec (Sum.elim (fun _ => aa) (Sum.elim y z))
        = D • Pi.single j 1 := by
      rw [hmv, hdec, hD]
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun c => ((D : ℚ))⁻¹ * ((Sum.elim (fun _ => aa) (Sum.elim y z) c : ℤ) : ℚ), ?_⟩
    have hkey : ∑ c, (((D : ℚ))⁻¹ * ((Sum.elim (fun _ => aa) (Sum.elim y z) c : ℤ) : ℚ)) • fam c
        = ((D : ℚ))⁻¹ • CQ.mulVec (fun c => ((Sum.elim (fun _ => aa) (Sum.elim y z) c : ℤ) : ℚ)) := by
      funext i
      simp only [hfam, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [hkey]
    have hcastmv : CQ.mulVec (fun c => ((Sum.elim (fun _ => aa) (Sum.elim y z) c : ℤ) : ℚ))
        = fun i => (((stackC B₁ B₂).mulVec (Sum.elim (fun _ => aa) (Sum.elim y z)) i : ℤ) : ℚ) := by
      funext i
      rw [hCQ, ← cast_mulVec]
    rw [hcastmv]
    have hfinal : (fun i => (((stackC B₁ B₂).mulVec (Sum.elim (fun _ => aa) (Sum.elim y z)) i : ℤ) : ℚ))
        = (D : ℚ) • (Pi.basisFun ℚ (Fin v) j : Fin v → ℚ) := by
      funext i
      rw [hDsingle]
      simp only [Pi.smul_apply, smul_eq_mul]
      push_cast
      rw [cast_single]
      simp [Pi.basisFun_apply]
    rw [hfinal, smul_smul, inv_mul_cancel₀ hDQ, one_smul]
  have htop : Submodule.span ℚ (Set.range fam) = ⊤ := eq_top_iff.mpr hspan_top
  have hrank := finrank_span_le_card (R := ℚ) (Set.range fam)
  rw [htop] at hrank
  have e1 : Module.finrank ℚ (⊤ : Submodule ℚ (Fin v → ℚ)) = Module.finrank ℚ (Fin v → ℚ) :=
    finrank_top ℚ (Fin v → ℚ)
  have e2 : Module.finrank ℚ (Fin v → ℚ) = v := by
    rw [Module.finrank_pi]
    exact Fintype.card_fin v
  rw [e1, e2] at hrank
  clear e1 e2
  have h2 : (Set.range fam).toFinset.card ≤ Fintype.card (Fin 1 ⊕ (Fin n₁ ⊕ Fin n₂)) := by
    rw [Set.toFinset_range]
    exact Finset.card_image_le.trans (by simp)
  have h3 := hrank.trans h2
  simpa [Fintype.card_sum] using h3

end SRGObstruction
