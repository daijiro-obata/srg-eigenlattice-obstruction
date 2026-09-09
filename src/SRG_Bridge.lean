/-
Bridge: from Mathlib's `SimpleGraph.IsSRGWith` to `SRGLike`, and the final theorem
`no_srg_630` in pure Mathlib vocabulary.
-/
import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import SRG_Instances

open Matrix SimpleGraph

namespace SRGObstruction

theorem isSRGWith_SRGLike {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n k l mu : ℕ}
    (h : G.IsSRGWith n k l mu) (e : V ≃ Fin n) :
    SRGLike n (k : ℤ) (l : ℤ) (mu : ℤ)
      ((G.adjMatrix ℤ).submatrix ⇑e.symm ⇑e.symm) := by
  have hcompl : (Gᶜ.adjMatrix ℤ)
      = (Matrix.of fun _ _ => (1 : ℤ)) - 1 - G.adjMatrix ℤ := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [SimpleGraph.adjMatrix_apply, Matrix.one_apply]
    · by_cases hadj : G.Adj i j
      · simp [SimpleGraph.adjMatrix_apply, Matrix.one_apply, hij, hadj, SimpleGraph.compl_adj]
      · simp [SimpleGraph.adjMatrix_apply, Matrix.one_apply, hij, hadj, SimpleGraph.compl_adj]
  have hns : ∀ (m : ℕ) (M : Matrix V V ℤ), m • M = (m : ℤ) • M :=
    fun m M => (Nat.cast_smul_eq_nsmul ℤ m M).symm
  have hquadV : (G.adjMatrix ℤ) * (G.adjMatrix ℤ)
      = ((l : ℤ) - mu) • G.adjMatrix ℤ + ((k : ℤ) - mu) • 1
        + (mu : ℤ) • (Matrix.of fun _ _ => (1 : ℤ)) := by
    have hm := h.matrix_eq (α := ℤ)
    rw [pow_two] at hm
    rw [hm, hcompl, hns, hns, hns]
    simp only [smul_sub]
    module
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
    have h1 := congrFun (congrFun (G.transpose_adjMatrix (α := ℤ)) (e.symm i)) (e.symm j)
    simpa [Matrix.transpose_apply] using h1
  · intro i
    simp [Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply]
  · funext i
    have h1 : ((G.adjMatrix ℤ).submatrix ⇑e.symm ⇑e.symm).mulVec (fun _ => (1 : ℤ)) i
        = ((G.adjMatrix ℤ).mulVec (fun _ => (1 : ℤ))) (e.symm i) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      exact Fintype.sum_equiv e.symm _ _ fun j => rfl
    rw [h1]
    have h2 := SimpleGraph.adjMatrix_mulVec_const_apply_of_regular (α := ℤ)
      (a := (1 : ℤ)) (v := e.symm i) h.regular
    simpa using h2
  · have hsub : ((G.adjMatrix ℤ).submatrix ⇑e.symm ⇑e.symm)
        * ((G.adjMatrix ℤ).submatrix ⇑e.symm ⇑e.symm)
        = ((G.adjMatrix ℤ) * (G.adjMatrix ℤ)).submatrix ⇑e.symm ⇑e.symm := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.submatrix_apply]
      exact Fintype.sum_equiv e.symm _ _ fun w => rfl
    rw [hsub, hquadV]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Matrix.of_apply, allOnes, EmbeddingLike.apply_eq_iff_eq]

/-- **Final theorem (pure Mathlib vocabulary).** No strongly regular graph with
parameters (630, 68, 1, 8) exists, over any finite vertex type. -/
theorem no_srg_630 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ¬ G.IsSRGWith 630 68 1 8 := by
  classical
  intro h
  have e : V ≃ Fin 630 := Fintype.equivFinOfCardEq h.card
  exact no_srglike_630_68_1_8 _ (isSRGWith_SRGLike G h e)

open scoped Classical in
/-- Variant without the decidability instance. -/
theorem no_srg_630' {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ¬ G.IsSRGWith 630 68 1 8 :=
  no_srg_630 G

end SRGObstruction
