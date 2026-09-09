/-
L1 (elementary part): eigenvector orthogonality, the Lagrange three-node identity,
column extraction, and the collapse of the k-eigenspace.
-/
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import SRG_Core

open Matrix

namespace SRGObstruction

variable {v : ℕ} {A : Matrix (Fin v) (Fin v) ℤ}

/-- `(c • 1) *ᵥ x = c • x`. -/
private lemma smulOne_mulVec (c : ℤ) (x : Fin v → ℤ) :
    (c • (1 : Matrix (Fin v) (Fin v) ℤ)).mulVec x = c • x := by
  funext i
  simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply, mul_ite,
    Finset.sum_ite_eq, mul_comm]

/-- Column extraction: if `M * B = 0` then each column of `B` is killed by `M`. -/
lemma mulVec_col_eq_zero {n : ℕ} {M : Matrix (Fin v) (Fin v) ℤ}
    {B : Matrix (Fin v) (Fin n) ℤ} (h : M * B = 0) (a : Fin n) :
    M.mulVec (fun i => B i a) = 0 := by
  funext i
  have h1 := congrFun (congrFun h i) a
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h1

/-- Columns of a kernel matrix for `A - θ•1` are `θ`-eigenvectors. -/
lemma eig_of_ker_col {n : ℕ} {θ : ℤ}
    {B : Matrix (Fin v) (Fin n) ℤ} (h : (A - θ • 1) * B = 0) (a : Fin n) :
    A.mulVec (fun i => B i a) = θ • (fun i => B i a) := by
  have h1 := mulVec_col_eq_zero h a
  rw [Matrix.sub_mulVec, smulOne_mulVec] at h1
  exact sub_eq_zero.mp h1

/-- Integer eigenvectors for distinct eigenvalues of a symmetric matrix are orthogonal. -/
lemma eig_orthogonal (hsym : Aᵀ = A) {θ₁ θ₂ : ℤ} {x y : Fin v → ℤ}
    (hx : A.mulVec x = θ₁ • x) (hy : A.mulVec y = θ₂ • y) (hne : θ₁ ≠ θ₂) :
    x ⬝ᵥ y = 0 := by
  have h1 : θ₁ * (x ⬝ᵥ y) = θ₂ * (x ⬝ᵥ y) := by
    calc θ₁ * (x ⬝ᵥ y) = (θ₁ • x) ⬝ᵥ y := by rw [smul_dotProduct, smul_eq_mul]
    _ = (A.mulVec x) ⬝ᵥ y := by rw [hx]
    _ = y ⬝ᵥ (A.mulVec x) := dotProduct_comm _ _
    _ = (Aᵀ.mulVec y) ⬝ᵥ x := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = (A.mulVec y) ⬝ᵥ x := by rw [hsym]
    _ = (θ₂ • y) ⬝ᵥ x := by rw [hy]
    _ = θ₂ * (y ⬝ᵥ x) := by rw [smul_dotProduct, smul_eq_mul]
    _ = θ₂ * (x ⬝ᵥ y) := by rw [dotProduct_comm]
  have h2 : (θ₁ - θ₂) * (x ⬝ᵥ y) = 0 := by
    rw [sub_mul, h1, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)

/-- Columns of kernel matrices for distinct eigenvalues are orthogonal. -/
lemma cols_orthogonal {n₁ n₂ : ℕ} (hsym : Aᵀ = A) {θ₁ θ₂ : ℤ} (hne : θ₁ ≠ θ₂)
    {B₁ : Matrix (Fin v) (Fin n₁) ℤ} {B₂ : Matrix (Fin v) (Fin n₂) ℤ}
    (h1 : (A - θ₁ • 1) * B₁ = 0) (h2 : (A - θ₂ • 1) * B₂ = 0) (a : Fin n₁) (b : Fin n₂) :
    (∑ i, B₁ i a * B₂ i b) = 0 := by
  have h3 := eig_orthogonal hsym (eig_of_ker_col h1 a) (eig_of_ker_col h2 b) hne
  simpa [dotProduct] using h3

/-- The all-ones vector is a `k`-eigenvector. -/
lemma one_eigvec {k l mu : ℤ} (h : SRGLike v k l mu A) :
    A.mulVec (fun _ => (1 : ℤ)) = k • (fun _ => (1 : ℤ)) := by
  rw [h.reg]
  funext i
  simp

/-- Column sums of a `θ`-kernel matrix vanish when `θ ≠ k`. -/
lemma col_sum_zero {k l mu : ℤ} (h : SRGLike v k l mu A) {θ : ℤ} (hne : k ≠ θ)
    {n : ℕ} {B : Matrix (Fin v) (Fin n) ℤ} (hB : (A - θ • 1) * B = 0) (a : Fin n) :
    (∑ i, B i a) = 0 := by
  have h3 := eig_orthogonal h.symm (one_eigvec h) (eig_of_ker_col hB a) hne
  simpa [dotProduct] using h3

/-- Collapse of the `k`-eigenspace: `c_k • x` is a multiple of the all-ones vector. -/
lemma ker_k_collapse {k l mu : ℤ} (h : SRGLike v k l mu A) {r s : ℤ}
    (hsum : r + s = l - mu) (hprod : r * s = mu - k)
    (x : Fin v → ℤ) (hx : A.mulVec x = k • x) :
    ((k - r) * (k - s)) • x = (mu * (∑ i, x i)) • (fun _ => (1 : ℤ)) := by
  have hspec := h.spectral hsum hprod
  have happ := congrArg (fun M : Matrix (Fin v) (Fin v) ℤ => M.mulVec x) hspec
  rw [← Matrix.mulVec_mulVec] at happ
  have hsx : (A - s • 1).mulVec x = (k - s) • x := by
    rw [Matrix.sub_mulVec, smulOne_mulVec, hx, ← sub_smul]
  have hrx : (A - r • 1).mulVec ((k - s) • x) = ((k - r) * (k - s)) • x := by
    rw [Matrix.mulVec_smul, Matrix.sub_mulVec, smulOne_mulVec, hx, ← sub_smul, smul_smul,
      mul_comm]
  rw [hsx, hrx] at happ
  have hJ : (mu • allOnes v).mulVec x = (mu * (∑ i, x i)) • (fun _ => (1 : ℤ)) := by
    funext i
    simp [allOnes, Matrix.mulVec, dotProduct, Matrix.smul_apply, Finset.mul_sum, mul_assoc]
  rw [hJ] at happ
  exact happ

/-- Lagrange three-node identity (valid for every square matrix). -/
lemma lagrange_three (A : Matrix (Fin v) (Fin v) ℤ) (k r s : ℤ) :
    (r - s) • ((A - r • 1) * (A - s • 1)) - (k - s) • ((A - k • 1) * (A - s • 1))
      + (k - r) • ((A - k • 1) * (A - r • 1))
    = ((k - r) * ((k - s) * (r - s))) • (1 : Matrix (Fin v) (Fin v) ℤ) := by
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    smul_smul, smul_sub]
  match_scalars <;> ring

end SRGObstruction
