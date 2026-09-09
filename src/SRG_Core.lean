/-
Core matrix lemmas for the srg determinant obstruction:
L0 (spectral identities), L3 (evenness of the quadratic form),
L5 (orthogonal stack determinant identity).
-/
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

open Matrix

namespace SRGObstruction

variable {v : ℕ}

/-- The all-ones matrix. -/
def allOnes (v : ℕ) : Matrix (Fin v) (Fin v) ℤ := Matrix.of fun _ _ => 1

/-- Matrix-level SRG axioms: symmetric, zero diagonal, row sums `k`, quadratic identity.
No 0/1 assumption on entries (strictly more general than graphs). -/
structure SRGLike (v : ℕ) (k l mu : ℤ) (A : Matrix (Fin v) (Fin v) ℤ) : Prop where
  symm : Aᵀ = A
  diag : ∀ i, A i i = 0
  reg  : A.mulVec (fun _ => 1) = fun _ => k
  quad : A * A = (l - mu) • A + (k - mu) • (1 : Matrix (Fin v) (Fin v) ℤ) + mu • allOnes v

private lemma symm_apply {A : Matrix (Fin v) (Fin v) ℤ} (h : Aᵀ = A) (i j : Fin v) :
    A j i = A i j := by
  have := congrFun (congrFun h i) j
  simpa [Matrix.transpose_apply] using this

namespace SRGLike

variable {k l mu : ℤ} {A : Matrix (Fin v) (Fin v) ℤ}

/-- L0a: `A · J = k J`. -/
lemma mul_allOnes (h : SRGLike v k l mu A) : A * allOnes v = k • allOnes v := by
  ext i j
  have hr := congrFun h.reg i
  simp only [Matrix.mulVec, dotProduct, mul_one] at hr
  simp only [allOnes, Matrix.mul_apply, Matrix.of_apply, mul_one, Matrix.smul_apply,
    smul_eq_mul]
  rw [hr]

/-- L0b: `J · A = k J`. -/
lemma allOnes_mul (h : SRGLike v k l mu A) : allOnes v * A = k • allOnes v := by
  ext i j
  have hr := congrFun h.reg j
  simp only [Matrix.mulVec, dotProduct, mul_one] at hr
  simp only [allOnes, Matrix.mul_apply, Matrix.of_apply, one_mul, Matrix.smul_apply,
    smul_eq_mul, mul_one]
  calc (∑ p, A p j) = ∑ p, A j p := Finset.sum_congr rfl fun p _ => symm_apply h.symm j p
    _ = k := hr

/-- L0c: spectral identity `(A - r·1)(A - s·1) = μ J`. -/
lemma spectral (h : SRGLike v k l mu A) {r s : ℤ}
    (hsum : r + s = l - mu) (hprod : r * s = mu - k) :
    (A - r • 1) * (A - s • 1) = mu • allOnes v := by
  have expand : (A - r • 1) * (A - s • 1)
      = A * A - (r + s) • A + (r * s) • (1 : Matrix (Fin v) (Fin v) ℤ) := by
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
      smul_smul]
    module
  rw [expand, h.quad, hsum]
  have hkmu : k - mu = -(r * s) := by rw [hprod]; ring
  rw [hkmu]
  module

end SRGLike

/-! ### L3: evenness of the quadratic form -/

theorem quadForm_even {A : Matrix (Fin v) (Fin v) ℤ}
    (hsym : Aᵀ = A) (hdiag : ∀ i, A i i = 0) (x : Fin v → ℤ) :
    2 ∣ x ⬝ᵥ A.mulVec x := by
  classical
  set f : Fin v × Fin v → ℤ := fun p => x p.1 * A p.1 p.2 * x p.2 with hf
  have hexp : x ⬝ᵥ A.mulVec x = ∑ p ∈ Finset.univ ×ˢ Finset.univ, f p := by
    rw [Finset.sum_product]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, hf]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsplit1 := Finset.sum_filter_add_sum_filter_not
    (Finset.univ ×ˢ Finset.univ) (fun p : Fin v × Fin v => p.1 < p.2) f
  have hsplit2 := Finset.sum_filter_add_sum_filter_not
    (Finset.filter (fun p : Fin v × Fin v => ¬ p.1 < p.2) (Finset.univ ×ˢ Finset.univ))
    (fun p : Fin v × Fin v => p.2 < p.1) f
  -- the strict-greater half equals the strict-less half
  have hswap : ∑ p ∈ Finset.filter (fun p : Fin v × Fin v => p.2 < p.1)
        (Finset.filter (fun p : Fin v × Fin v => ¬ p.1 < p.2) (Finset.univ ×ˢ Finset.univ)), f p
      = ∑ p ∈ Finset.filter (fun p : Fin v × Fin v => p.1 < p.2)
        (Finset.univ ×ˢ Finset.univ), f p := by
    refine Finset.sum_nbij' (fun p => p.swap) (fun p => p.swap) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact hp.2
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨lt_asymm hp, hp⟩
    · intro p _; exact Prod.swap_swap p
    · intro p _; exact Prod.swap_swap p
    · intro p _
      simp only [hf, Prod.fst_swap, Prod.snd_swap]
      rw [symm_apply hsym p.1 p.2]
      ring
  -- the non-comparable part is the diagonal, which vanishes
  have hdiagsum : ∑ p ∈ Finset.filter (fun p : Fin v × Fin v => ¬ p.2 < p.1)
        (Finset.filter (fun p : Fin v × Fin v => ¬ p.1 < p.2) (Finset.univ ×ˢ Finset.univ)), f p
      = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    have hpe : p.1 = p.2 := le_antisymm (not_lt.mp hp.2) (not_lt.mp hp.1)
    simp [hf, ← hpe, hdiag p.1]
  have htotal : x ⬝ᵥ A.mulVec x
      = (∑ p ∈ Finset.filter (fun p : Fin v × Fin v => p.1 < p.2)
          (Finset.univ ×ˢ Finset.univ), f p) * 2 := by
    rw [hexp, ← hsplit1, ← hsplit2, hswap, hdiagsum]
    try ring
  exact ⟨_, by rw [htotal]; ring⟩

/-- L3 corollary: an integer eigenvector for an odd eigenvalue has even norm. -/
theorem eigvec_norm_even {A : Matrix (Fin v) (Fin v) ℤ}
    (hsym : Aᵀ = A) (hdiag : ∀ i, A i i = 0) {θ : ℤ} (hθ : Odd θ)
    (x : Fin v → ℤ) (hx : A.mulVec x = θ • x) : 2 ∣ x ⬝ᵥ x := by
  have h1 : x ⬝ᵥ A.mulVec x = θ * (x ⬝ᵥ x) := by
    rw [hx]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 := quadForm_even hsym hdiag x
  rw [h1] at h2
  rcases hθ with ⟨t, ht⟩
  rcases h2 with ⟨c, hc⟩
  refine ⟨c - t * (x ⬝ᵥ x), ?_⟩
  have hkey : (2 * t + 1) * (x ⬝ᵥ x) = 2 * c := by
    rw [← hc, ht]
  linarith [hkey]

/-! ### L5: orthogonal stack determinant identity -/

theorem det_orthogonal_stack {n₁ n₂ : ℕ}
    (B₁ : Matrix (Fin v) (Fin n₁) ℤ) (B₂ : Matrix (Fin v) (Fin n₂) ℤ)
    (e : (Fin 1 ⊕ (Fin n₁ ⊕ Fin n₂)) ≃ Fin v)
    (h1 : ∀ a, (∑ i, B₁ i a) = 0) (h2 : ∀ b, (∑ i, B₂ i b) = 0)
    (h12 : ∀ a b, (∑ i, B₁ i a * B₂ i b) = 0) :
    ∃ d : ℤ, d * d = (v : ℤ) * (B₁ᵀ * B₁).det * (B₂ᵀ * B₂).det := by
  classical
  set C : Matrix (Fin v) (Fin 1 ⊕ (Fin n₁ ⊕ Fin n₂)) ℤ :=
    Matrix.of (fun i c => Sum.elim (fun _ => (1 : ℤ))
      (Sum.elim (fun a => B₁ i a) (fun b => B₂ i b)) c) with hC
  set X : Matrix (Fin 1 ⊕ (Fin n₁ ⊕ Fin n₂)) (Fin 1 ⊕ (Fin n₁ ⊕ Fin n₂)) ℤ :=
    C.submatrix e id with hX
  have hXX : Xᵀ * X = Cᵀ * C := by
    ext a b
    simp only [hX, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id]
    exact Fintype.sum_equiv e _ _ fun i => rfl
  have hCtC : Cᵀ * C = Matrix.fromBlocks
      (Matrix.of fun _ _ => (v : ℤ)) 0 0
      (Matrix.fromBlocks (B₁ᵀ * B₁) 0 0 (B₂ᵀ * B₂)) := by
    ext a b
    rcases a with a | a
    · rcases b with b | b
      · simp [hC, Matrix.mul_apply, Matrix.transpose_apply, Finset.card_univ]
      · rcases b with b | b
        · simpa [hC, Matrix.mul_apply, Matrix.transpose_apply] using h1 b
        · simpa [hC, Matrix.mul_apply, Matrix.transpose_apply] using h2 b
    · rcases a with a | a
      · rcases b with b | b
        · simpa [hC, Matrix.mul_apply, Matrix.transpose_apply] using h1 a
        · rcases b with b | b
          · simp [hC, Matrix.mul_apply, Matrix.transpose_apply]
          · simpa [hC, Matrix.mul_apply, Matrix.transpose_apply] using h12 a b
      · rcases b with b | b
        · simpa [hC, Matrix.mul_apply, Matrix.transpose_apply] using h2 a
        · rcases b with b | b
          · simpa [hC, Matrix.mul_apply, Matrix.transpose_apply, mul_comm] using h12 b a
          · simp [hC, Matrix.mul_apply, Matrix.transpose_apply]
  refine ⟨X.det, ?_⟩
  have hd : X.det * X.det = (Xᵀ * X).det := by
    rw [Matrix.det_mul, Matrix.det_transpose]
  rw [hd, hXX, hCtC]
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁]
  have hv : (Matrix.of fun _ _ => (v : ℤ) : Matrix (Fin 1) (Fin 1) ℤ).det = v := by
    simp
  rw [hv]
  ring

end SRGObstruction
