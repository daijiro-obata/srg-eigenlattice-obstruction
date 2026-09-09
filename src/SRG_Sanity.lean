/-
Sanity controls: the modeling predicates (SRGLike, IsSRGWith) are inhabited.
-/
import SRG_Bridge

open Matrix SimpleGraph

namespace SRGObstruction

/-- Positive control 1: `SRGLike` is satisfiable (the one-point graph). -/
example : SRGLike 1 0 0 0 (0 : Matrix (Fin 1) (Fin 1) ℤ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · intro i; simp
  · funext i; simp [Matrix.mulVec]
  · simp [allOnes]

/-- Positive control 2: `IsSRGWith` is satisfiable (the empty graph, via Mathlib). -/
example : (⊥ : SimpleGraph (Fin 5)).IsSRGWith 5 0 0 0 := by
  have h := SimpleGraph.bot_strongly_regular (V := Fin 5) (ℓ := 0)
  simpa using h

end SRGObstruction
