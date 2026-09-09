/-
L1 (counting, part A): the stacked family {𝟏} ∪ cols(B_r) ∪ cols(B_s) is injective,
hence 1 + n_r + n_s ≤ v.
-/
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import SRG_Core
import SRG_Spectra

open Matrix

namespace SRGObstruction

variable {v : ℕ} {A : Matrix (Fin v) (Fin v) ℤ}

/-- The stacked matrix `[𝟏 | B₁ | B₂]`. -/
def stackC {n₁ n₂ : ℕ} (B₁ : Matrix (Fin v) (Fin n₁) ℤ) (B₂ : Matrix (Fin v) (Fin n₂) ℤ) :
    Matrix (Fin v) (Fin 1 ⊕ (Fin n₁ ⊕ Fin n₂)) ℤ :=
  Matrix.of fun i c => Sum.elim (fun _ => (1 : ℤ))
    (Sum.elim (fun a => B₁ i a) (fun b => B₂ i b)) c

lemma stackC_mulVec {n₁ n₂ : ℕ} (B₁ : Matrix (Fin v) (Fin n₁) ℤ)
    (B₂ : Matrix (Fin v) (Fin n₂) ℤ) (g : (Fin 1 ⊕ (Fin n₁ ⊕ Fin n₂)) → ℤ) :
    (stackC B₁ B₂).mulVec g
      = (g (Sum.inl 0)) • (fun _ => (1 : ℤ))
        + B₁.mulVec (fun a => g (Sum.inr (Sum.inl a)))
        + B₂.mulVec (fun b => g (Sum.inr (Sum.inr b))) := by
  funext i
  simp only [stackC, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, mul_one]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_one]
  ring_nf

/-- `⟨B u, x⟩ = ⟨Bᵀ x, u⟩`. -/
lemma dot_mulVec_eq {m : ℕ} (x : Fin v → ℤ) (B : Matrix (Fin v) (Fin m) ℤ) (u : Fin m → ℤ) :
    (B.mulVec u) ⬝ᵥ x = (Bᵀ.mulVec x) ⬝ᵥ u := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- Cross Gram of kernel matrices for distinct eigenvalues vanishes. -/
lemma gram_cross_zero {n₁ n₂ : ℕ} (hsym : Aᵀ = A) {θ₁ θ₂ : ℤ} (hne : θ₁ ≠ θ₂)
    {B₁ : Matrix (Fin v) (Fin n₁) ℤ} {B₂ : Matrix (Fin v) (Fin n₂) ℤ}
    (h1 : (A - θ₁ • 1) * B₁ = 0) (h2 : (A - θ₂ • 1) * B₂ = 0) :
    B₁ᵀ * B₂ = 0 := by
  ext a b
  simpa [Matrix.mul_apply, Matrix.transpose_apply] using cols_orthogonal hsym hne h1 h2 a b

/-- All-ones against a kernel matrix (θ ≠ k) vanishes. -/
lemma transpose_mulVec_one_eq_zero {k l mu : ℤ} (h : SRGLike v k l mu A) {θ : ℤ}
    (hne : k ≠ θ) {n : ℕ} {B : Matrix (Fin v) (Fin n) ℤ} (hB : (A - θ • 1) * B = 0) :
    Bᵀ.mulVec (fun _ => (1 : ℤ)) = 0 := by
  funext a
  have h1 := col_sum_zero h hne hB a
  simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using h1

/-- A vector with vanishing self inner product is zero. -/
lemma eq_zero_of_selfdot (x : Fin v → ℤ) (h : x ⬝ᵥ x = 0) : x = 0 := by
  have h1 : ∀ j ∈ Finset.univ, (0 : ℤ) ≤ x j * x j := fun j _ => mul_self_nonneg _
  have h2 : ∀ j ∈ Finset.univ, x j * x j = 0 := by
    rw [← Finset.sum_eq_zero_iff_of_nonneg h1]
    simpa [dotProduct] using h
  funext i
  exact mul_self_eq_zero.mp (h2 i (Finset.mem_univ i))

/-- Part A core: the stack has trivial kernel. -/
theorem stackC_inj {k l mu : ℤ} (h : SRGLike v k l mu A) (hv : 0 < v)
    {r s : ℤ} (hkr : k ≠ r) (hks : k ≠ s) (hrs : r ≠ s)
    {n₁ n₂ : ℕ} {B₁ : Matrix (Fin v) (Fin n₁) ℤ} {B₂ : Matrix (Fin v) (Fin n₂) ℤ}
    (hB₁ : (A - r • 1) * B₁ = 0) (hB₂ : (A - s • 1) * B₂ = 0)
    (hinj₁ : ∀ u, B₁.mulVec u = 0 → u = 0) (hinj₂ : ∀ u, B₂.mulVec u = 0 → u = 0)
    (g : (Fin 1 ⊕ (Fin n₁ ⊕ Fin n₂)) → ℤ) (hg : (stackC B₁ B₂).mulVec g = 0) :
    g = 0 := by
  rw [stackC_mulVec] at hg
  set a : ℤ := g (Sum.inl 0) with ha
  set u : Fin n₁ → ℤ := fun a => g (Sum.inr (Sum.inl a)) with hu
  set w : Fin n₂ → ℤ := fun b => g (Sum.inr (Sum.inr b)) with hw
  set x₁ : Fin v → ℤ := B₁.mulVec u with hx₁
  set x₂ : Fin v → ℤ := B₂.mulVec w with hx₂
  -- pair with the all-ones vector
  have hones : (a • (fun _ => (1:ℤ)) + x₁ + x₂) ⬝ᵥ (fun _ => (1:ℤ)) = 0 := by
    rw [hg]; simp [dotProduct]
  have h11 : ((fun _ => (1:ℤ)) : Fin v → ℤ) ⬝ᵥ (fun _ => (1:ℤ)) = (v : ℤ) := by
    simp [dotProduct, Finset.card_univ]
  have hx₁1 : x₁ ⬝ᵥ (fun _ => (1:ℤ)) = 0 := by
    rw [hx₁, dot_mulVec_eq, transpose_mulVec_one_eq_zero h hkr hB₁, zero_dotProduct]
  have hx₂1 : x₂ ⬝ᵥ (fun _ => (1:ℤ)) = 0 := by
    rw [hx₂, dot_mulVec_eq, transpose_mulVec_one_eq_zero h hks hB₂, zero_dotProduct]
  have ha0 : a = 0 := by
    rw [add_dotProduct, add_dotProduct, smul_dotProduct, h11, hx₁1, hx₂1, add_zero, add_zero,
      smul_eq_mul] at hones
    have hvne : (v : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hv.ne'
    exact (mul_eq_zero.mp hones).resolve_right hvne
  rw [ha0, zero_smul, zero_add] at hg
  -- x₁ ⟂ x₂
  have hcross : x₁ ⬝ᵥ x₂ = 0 := by
    rw [hx₁, dot_mulVec_eq]
    have : B₁ᵀ.mulVec x₂ = 0 := by
      rw [hx₂, Matrix.mulVec_mulVec, gram_cross_zero h.symm hrs hB₁ hB₂, Matrix.zero_mulVec]
    rw [this, zero_dotProduct]
  have hx₁0 : x₁ = 0 := by
    have hsum : x₁ + x₂ = 0 := hg
    have hx12 : x₂ = -x₁ := by
      funext i
      have h6 := congrFun hsum i
      simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at h6 ⊢
      linarith
    apply eq_zero_of_selfdot
    have := hcross
    rw [hx12] at this
    simpa using this
  have hx₂0 : x₂ = 0 := by
    have hsum : x₁ + x₂ = 0 := hg
    rw [hx₁0, zero_add] at hsum
    exact hsum
  have hu0 : u = 0 := hinj₁ u (by rw [← hx₁]; exact hx₁0)
  have hw0 : w = 0 := hinj₂ w (by rw [← hx₂]; exact hx₂0)
  funext c
  rcases c with z | c
  · have hz : z = 0 := Subsingleton.elim z 0
    rw [hz]
    exact ha0
  · rcases c with a' | b'
    · exact congrFun hu0 a'
    · exact congrFun hw0 b'

/-- Part A conclusion: `1 + n₁ + n₂ ≤ v`. -/
theorem stack_card_le {k l mu : ℤ} (h : SRGLike v k l mu A) (hv : 0 < v)
    {r s : ℤ} (hkr : k ≠ r) (hks : k ≠ s) (hrs : r ≠ s)
    {n₁ n₂ : ℕ} {B₁ : Matrix (Fin v) (Fin n₁) ℤ} {B₂ : Matrix (Fin v) (Fin n₂) ℤ}
    (hB₁ : (A - r • 1) * B₁ = 0) (hB₂ : (A - s • 1) * B₂ = 0)
    (hinj₁ : ∀ u, B₁.mulVec u = 0 → u = 0) (hinj₂ : ∀ u, B₂.mulVec u = 0 → u = 0) :
    1 + (n₁ + n₂) ≤ v := by
  classical
  have hli : LinearIndependent ℤ (fun c => fun i => (stackC B₁ B₂) i c) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmv : (stackC B₁ B₂).mulVec g = 0 := by
      funext i
      have h1 := congrFun hg i
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm] using h1
    have h2 := stackC_inj h hv hkr hks hrs hB₁ hB₂ hinj₁ hinj₂ g hmv
    exact fun c => congrFun h2 c
  have hcard := hli.fintype_card_le_finrank
  rw [Module.finrank_pi] at hcard
  simpa [Fintype.card_sum] using hcard

/-! ### Part B: the Lagrange decomposition of a scaled vector -/

/-- `(c • M) *ᵥ x = c • (M *ᵥ x)`. -/
private lemma smul_mulVec' {m n : ℕ} (c : ℤ) (M : Matrix (Fin m) (Fin n) ℤ) (x : Fin n → ℤ) :
    (c • M).mulVec x = c • M.mulVec x := by
  funext i
  simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Finset.mul_sum, mul_assoc]

/-- `(c • 1) *ᵥ x = c • x` (local copy). -/
private lemma smulOne_mulVec' (c : ℤ) (x : Fin v → ℤ) :
    (c • (1 : Matrix (Fin v) (Fin v) ℤ)).mulVec x = c • x := by
  rw [smul_mulVec']
  funext i
  simp [Matrix.mulVec, dotProduct, Matrix.one_apply, mul_ite, Finset.sum_ite_eq]

/-- Polynomials in `A` commute. -/
lemma sub_smul_one_mul_comm (A : Matrix (Fin v) (Fin v) ℤ) (a b : ℤ) :
    (A - a • 1) * (A - b • 1) = (A - b • 1) * (A - a • 1) := by
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul]
  match_scalars <;> ring

lemma sub_mul_allOnes {k l mu : ℤ} (h : SRGLike v k l mu A) :
    (A - k • 1) * allOnes v = 0 := by
  rw [sub_mul, h.mul_allOnes, Matrix.smul_mul, one_mul, sub_self]

lemma nodeK_ker {k l mu : ℤ} (h : SRGLike v k l mu A) {r s : ℤ}
    (hsum : r + s = l - mu) (hprod : r * s = mu - k) :
    (A - k • 1) * ((A - r • 1) * (A - s • 1)) = 0 := by
  rw [h.spectral hsum hprod, Matrix.mul_smul, sub_mul_allOnes h, smul_zero]

lemma nodeR_ker {k l mu : ℤ} (h : SRGLike v k l mu A) {r s : ℤ}
    (hsum : r + s = l - mu) (hprod : r * s = mu - k) :
    (A - r • 1) * ((A - k • 1) * (A - s • 1)) = 0 := by
  rw [← mul_assoc, sub_smul_one_mul_comm A r k, mul_assoc, nodeK_ker h hsum hprod]

lemma nodeS_ker {k l mu : ℤ} (h : SRGLike v k l mu A) {r s : ℤ}
    (hsum : r + s = l - mu) (hprod : r * s = mu - k) :
    (A - s • 1) * ((A - k • 1) * (A - r • 1)) = 0 := by
  rw [← mul_assoc, sub_smul_one_mul_comm A s k, mul_assoc, sub_smul_one_mul_comm A s r,
    nodeK_ker h hsum hprod]

/-- Part B: every vector, scaled by `c_k · W`, decomposes over `{𝟏} ∪ Im B₁ ∪ Im B₂`. -/
theorem span_decomposition {k l mu : ℤ} (h : SRGLike v k l mu A) {r s : ℤ}
    (hsum : r + s = l - mu) (hprod : r * s = mu - k)
    {n₁ n₂ : ℕ} {B₁ : Matrix (Fin v) (Fin n₁) ℤ} {B₂ : Matrix (Fin v) (Fin n₂) ℤ}
    (hspan₁ : ∀ w : Fin v → ℤ, (A - r • 1).mulVec w = 0 → ∃ u, B₁.mulVec u = w)
    (hspan₂ : ∀ w : Fin v → ℤ, (A - s • 1).mulVec w = 0 → ∃ u, B₂.mulVec u = w)
    (w : Fin v → ℤ) :
    ∃ (aa : ℤ) (y : Fin n₁ → ℤ) (z : Fin n₂ → ℤ),
      aa • (fun _ => (1 : ℤ)) + B₁.mulVec y + B₂.mulVec z
        = ((k - r) * (k - s) * ((k - r) * ((k - s) * (r - s)))) • w := by
  have hmaster := congrArg (fun M : Matrix (Fin v) (Fin v) ℤ => M.mulVec w)
    (lagrange_three A k r s)
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, smul_mulVec', smulOne_mulVec',
    Matrix.one_mulVec] at hmaster
  -- kernel memberships of the three projector images
  have hkerR : (A - r • 1).mulVec (((A - k • 1) * (A - s • 1)).mulVec w) = 0 := by
    rw [Matrix.mulVec_mulVec, nodeR_ker h hsum hprod, Matrix.zero_mulVec]
  have hkerS : (A - s • 1).mulVec (((A - k • 1) * (A - r • 1)).mulVec w) = 0 := by
    rw [Matrix.mulVec_mulVec, nodeS_ker h hsum hprod, Matrix.zero_mulVec]
  obtain ⟨y₀, hy₀⟩ := hspan₁ _ hkerR
  obtain ⟨z₀, hz₀⟩ := hspan₂ _ hkerS
  have hkeig : A.mulVec (((A - r • 1) * (A - s • 1)).mulVec w)
      = k • (((A - r • 1) * (A - s • 1)).mulVec w) := by
    have h0 : (A - k • 1).mulVec (((A - r • 1) * (A - s • 1)).mulVec w) = 0 := by
      rw [Matrix.mulVec_mulVec, nodeK_ker h hsum hprod, Matrix.zero_mulVec]
    rw [Matrix.sub_mulVec, smulOne_mulVec'] at h0
    exact sub_eq_zero.mp h0
  have hcol := ker_k_collapse h hsum hprod _ hkeig
  -- multiply the master identity by c_k and substitute
  have hM2 := congrArg (fun t : Fin v → ℤ => ((k - r) * (k - s)) • t) hmaster
  simp only [smul_sub, smul_add, smul_smul] at hM2
  rw [show (k - r) * (k - s) * (r - s) = (r - s) * ((k - r) * (k - s)) from by ring,
    ← smul_smul, hcol, smul_smul, ← hy₀, ← hz₀] at hM2
  rw [sub_eq_add_neg, ← neg_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul] at hM2
  exact ⟨_, _, _, hM2⟩

end SRGObstruction
