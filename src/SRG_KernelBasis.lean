/-
L2: the integer kernel of a square integer matrix admits a finite basis matrix `B`
with the three properties needed by L4/L5: columns in the kernel, spanning, and
independence. Uses `Submodule.basisOfPid` (ℤ is a PID).
DRAFT — compile after the FreeModule.PID cone is built.
-/
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int

open Matrix

namespace SRGObstruction

variable {v : ℕ}

/-- The integer kernel of `M` as a submodule of `Fin v → ℤ` (no `toLin'` needed). -/
def kerSubmodule (M : Matrix (Fin v) (Fin v) ℤ) : Submodule ℤ (Fin v → ℤ) where
  carrier := {w | M.mulVec w = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [Matrix.mulVec_add, ha, hb, add_zero]
  zero_mem' := by
    simp only [Set.mem_setOf_eq, Matrix.mulVec_zero]
  smul_mem' := by
    intro c w hw
    simp only [Set.mem_setOf_eq] at hw ⊢
    rw [Matrix.mulVec_smul, hw, smul_zero]

@[simp] lemma mem_kerSubmodule {M : Matrix (Fin v) (Fin v) ℤ} {w : Fin v → ℤ} :
    w ∈ kerSubmodule M ↔ M.mulVec w = 0 := Iff.rfl

/-- L2: existence of a kernel basis matrix. -/
theorem exists_kernel_basis (M : Matrix (Fin v) (Fin v) ℤ) :
    ∃ (n : ℕ) (B : Matrix (Fin v) (Fin n) ℤ),
      M * B = 0 ∧
      (∀ w : Fin v → ℤ, M.mulVec w = 0 → ∃ u : Fin n → ℤ, B.mulVec u = w) ∧
      (∀ u : Fin n → ℤ, B.mulVec u = 0 → u = 0) := by
  classical
  obtain ⟨n, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin v)) (kerSubmodule M)
  set B : Matrix (Fin v) (Fin n) ℤ := Matrix.of fun i a => (b a : Fin v → ℤ) i with hB
  have hcol : ∀ (u : Fin n → ℤ), B.mulVec u = ∑ a, u a • ((b a : Fin v → ℤ)) := by
    intro u
    funext i
    simp only [hB, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  refine ⟨n, B, ?_, ?_, ?_⟩
  · -- columns lie in the kernel
    ext i a
    have hmem : M.mulVec ((b a : Fin v → ℤ)) = 0 := (b a).2
    have h1 : (M * B) i a = (M.mulVec ((b a : Fin v → ℤ))) i := by
      simp [hB, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [h1, hmem]
    simp
  · -- spanning
    intro w hw
    refine ⟨fun a => b.repr ⟨w, hw⟩ a, ?_⟩
    rw [hcol]
    have hsum := b.sum_repr ⟨w, hw⟩
    have hval := congrArg Subtype.val hsum
    simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul] at hval
    exact hval
  · -- independence
    intro u hu
    have hli : LinearIndependent ℤ (fun a => ((b a : Fin v → ℤ))) :=
      b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
    have h0 : ∑ a, u a • ((b a : Fin v → ℤ)) = 0 := by
      rw [← hcol, hu]
    funext a
    exact Fintype.linearIndependent_iff.mp hli u h0 a

end SRGObstruction
