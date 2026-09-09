/-
L4: mod-p nondegeneracy of the Gram matrix of a kernel lattice (the N-matrix trick).
Main results:
* `det_not_dvd_of_modp_inj` — a square integer matrix that is injective mod p has
  determinant not divisible by p (finiteness argument over `ZMod p`, no field theory).
* `gram_det_not_dvd` — the Gram matrix `BᵀB` of a spanning family of a saturated
  kernel lattice equipped with an N-matrix has determinant prime to p when `p ∤ c`.
-/
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Linarith

open Matrix

namespace SRGObstruction

/-! ### Part 1: mod-p injectivity forces `p ∤ det` -/

theorem det_not_dvd_of_modp_inj {n : ℕ} (p : ℕ) [hp : Fact p.Prime]
    (G : Matrix (Fin n) (Fin n) ℤ)
    (hINJ : ∀ y : Fin n → ℤ, (∀ a, (p : ℤ) ∣ (G.mulVec y) a) → ∀ a, (p : ℤ) ∣ y a) :
    ¬ (p : ℤ) ∣ G.det := by
  classical
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  haveI : Fact (1 < p) := ⟨hp.out.one_lt⟩
  intro hdvd
  set f := Int.castRingHom (ZMod p) with hf
  set Gp : Matrix (Fin n) (Fin n) (ZMod p) := G.map f with hGp
  -- kernel over ZMod p is trivial
  have hker : ∀ z : Fin n → ZMod p, Gp.mulVec z = 0 → z = 0 := by
    intro z hz
    set y : Fin n → ℤ := fun a => ((z a).val : ℤ) with hy
    have hyc : ∀ a, ((y a : ℤ) : ZMod p) = z a := by
      intro a
      simp only [hy, Int.cast_natCast]
      exact ZMod.natCast_rightInverse (z a)
    have hdvdy : ∀ i, (p : ℤ) ∣ (G.mulVec y) i := by
      intro i
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hcast : (((G.mulVec y) i : ℤ) : ZMod p) = (Gp.mulVec z) i := by
        simp only [Matrix.mulVec, dotProduct, hGp, Matrix.map_apply]
        push_cast
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hyc a]
        simp [hf]
      rw [hcast, hz]
      simp
    have hall := hINJ y hdvdy
    funext a
    have h5 : ((y a : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hall a)
    rw [hyc a] at h5
    simpa using h5
  -- hence `mulVec` is injective, hence surjective by finiteness
  have hinj2 : Function.Injective (fun z : Fin n → ZMod p => Gp.mulVec z) := by
    intro u1 u2 h12
    have h0 : Gp.mulVec (u1 - u2) = 0 := by
      rw [Matrix.mulVec_sub]
      simpa [sub_eq_zero] using h12
    exact sub_eq_zero.mp (hker _ h0)
  have hsurj := Finite.injective_iff_surjective.mp hinj2
  -- assemble a right inverse and contradict `det Gp = 0`
  choose sol hsol using fun j : Fin n => hsurj (Pi.single j 1)
  set H : Matrix (Fin n) (Fin n) (ZMod p) := Matrix.of fun i j => sol j i with hH
  have hGH : Gp * H = 1 := by
    ext i j
    have h1 : (Gp * H) i j = (Gp.mulVec (sol j)) i := by
      simp [hH, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hs : Gp.mulVec (sol j) = Pi.single j 1 := hsol j
    rw [h1, hs]
    simp [Pi.single_apply, Matrix.one_apply, eq_comm]
  have hdet1 : Gp.det * H.det = 1 := by
    rw [← Matrix.det_mul, hGH, Matrix.det_one]
  have hdet0 : Gp.det = 0 := by
    have hmd : (G.map ⇑f).det = f G.det := (RingHom.map_det f G).symm
    rw [hGp, hmd]
    simpa [hf] using (ZMod.intCast_zmod_eq_zero_iff_dvd G.det p).mpr hdvd
  rw [hdet0, zero_mul] at hdet1
  exact zero_ne_one hdet1

/-! ### Part 2: the N-matrix argument -/

theorem gram_modp_inj {v n : ℕ} (p : ℕ) [hp : Fact p.Prime]
    (M N : Matrix (Fin v) (Fin v) ℤ) (B : Matrix (Fin v) (Fin n) ℤ) (c : ℤ)
    (hNsymm : Nᵀ = N)
    (hMN : M * N = 0)
    (hNB : N * B = c • B)
    (hMB : M * B = 0)
    (hspan : ∀ w : Fin v → ℤ, M.mulVec w = 0 → ∃ u : Fin n → ℤ, B.mulVec u = w)
    (hinj : ∀ u : Fin n → ℤ, B.mulVec u = 0 → u = 0)
    (hc : ¬ (p : ℤ) ∣ c)
    (y : Fin n → ℤ) (hGy : ∀ a, (p : ℤ) ∣ ((Bᵀ * B).mulVec y) a) :
    ∀ a, (p : ℤ) ∣ y a := by
  classical
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  set x : Fin v → ℤ := B.mulVec y with hxdef
  have hsmulmv : ∀ {s t : ℕ} (c' : ℤ) (M' : Matrix (Fin s) (Fin t) ℤ) (u : Fin t → ℤ),
      (c' • M').mulVec u = c' • (M'.mulVec u) := by
    intro s t c' M' u
    funext i
    simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Finset.mul_sum, mul_assoc]
  -- N x = c x
  have hNx : N.mulVec x = c • x := by
    rw [hxdef, Matrix.mulVec_mulVec, hNB, hsmulmv]
  -- pairings of x with the lattice are divisible by p
  have hBx : ∀ a, (p : ℤ) ∣ (Bᵀ.mulVec x) a := by
    intro a
    have h1 : Bᵀ.mulVec x = (Bᵀ * B).mulVec y := by
      rw [hxdef, Matrix.mulVec_mulVec]
    rw [h1]
    exact hGy a
  have hxu : ∀ u : Fin n → ℤ, (p : ℤ) ∣ x ⬝ᵥ B.mulVec u := by
    intro u
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [dotProduct]
    exact Finset.dvd_sum fun a _ => Dvd.dvd.mul_right (hBx a) _
  -- c · ⟨x, z⟩ is divisible by p for every integer vector z
  have hcx : ∀ z : Fin v → ℤ, (p : ℤ) ∣ c * (x ⬝ᵥ z) := by
    intro z
    have hzker : M.mulVec (N.mulVec z) = 0 := by
      rw [Matrix.mulVec_mulVec, hMN, Matrix.zero_mulVec]
    obtain ⟨u, hu⟩ := hspan _ hzker
    have h1 : c * (x ⬝ᵥ z) = x ⬝ᵥ N.mulVec z := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hNsymm, hNx,
        smul_dotProduct, smul_eq_mul]
    rw [h1, ← hu]
    exact hxu u
  -- hence p divides every coordinate of x
  have hxdvd : ∀ i, (p : ℤ) ∣ x i := by
    intro i
    have h2 := hcx (Pi.single i 1)
    rw [dotProduct_single, mul_one] at h2
    exact (hpZ.dvd_mul.mp h2).resolve_left hc
  choose w hw using fun i => hxdvd i
  have hx_eq : x = (p : ℤ) • w := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul]
    exact (hw i).symm ▸ (hw i)
  -- x/p still lies in the kernel
  have hMx : M.mulVec x = 0 := by
    rw [hxdef, Matrix.mulVec_mulVec, hMB, Matrix.zero_mulVec]
  have hMw : M.mulVec w = 0 := by
    have h2 : (p : ℤ) • M.mulVec w = 0 := by
      rw [← Matrix.mulVec_smul, ← hx_eq, hMx]
    funext i
    have h3 := congrFun h2 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
    have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.out.ne_zero
    exact (mul_eq_zero.mp h3).resolve_left hp0
  -- so x = p · (B y') and injectivity gives p ∣ y
  obtain ⟨y', hy'⟩ := hspan w hMw
  have hyp : B.mulVec (y - (p : ℤ) • y') = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hy', ← hxdef, hx_eq, sub_self]
  have hzero := hinj _ hyp
  intro a
  have h4 := congrFun hzero a
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at h4
  exact ⟨y' a, h4⟩

/-- L4: the Gram determinant of a kernel-lattice basis is prime to `p` when `p ∤ c`. -/
theorem gram_det_not_dvd {v n : ℕ} (p : ℕ) [Fact p.Prime]
    (M N : Matrix (Fin v) (Fin v) ℤ) (B : Matrix (Fin v) (Fin n) ℤ) (c : ℤ)
    (hNsymm : Nᵀ = N) (hMN : M * N = 0) (hNB : N * B = c • B) (hMB : M * B = 0)
    (hspan : ∀ w : Fin v → ℤ, M.mulVec w = 0 → ∃ u : Fin n → ℤ, B.mulVec u = w)
    (hinj : ∀ u : Fin n → ℤ, B.mulVec u = 0 → u = 0)
    (hc : ¬ (p : ℤ) ∣ c) :
    ¬ (p : ℤ) ∣ (Bᵀ * B).det :=
  det_not_dvd_of_modp_inj p (Bᵀ * B) fun y hy =>
    gram_modp_inj p M N B c hNsymm hMN hNB hMB hspan hinj hc y hy

end SRGObstruction
