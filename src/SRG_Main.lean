/-
L7: the assembled Branch-D obstruction. From an `SRGLike` matrix and the arithmetic
side conditions, derive `False` via the mod-4 double evaluation of the Gram determinant.
-/
import SRG_Glue
import SRG_KernelBasis
import SRG_CountQ
import SRG_Trace
import SRG_Mod4Arith
import L6_EvenDet

open Matrix

namespace SRGObstruction

theorem branchD_core {v : ℕ} {k l mu : ℤ} {A : Matrix (Fin v) (Fin v) ℤ}
    (h : SRGLike v k l mu A)
    (r s : ℤ) (f g : ℕ)
    (hsum : r + s = l - mu) (hprod : r * s = mu - k)
    (hkr : k ≠ r) (hks : k ≠ s) (hrs : r ≠ s)
    (hrodd : Odd r)
    (hc₁odd : Odd ((r - k) * (r - s)))
    (hc₂ne : (s - k) * (s - r) ≠ 0)
    (hfg : 1 + (f + g) = v)
    (htr : k + (f : ℤ) * r + (g : ℤ) * s = 0)
    (hp3 : ∀ p : ℕ, p.Prime → p % 4 = 3 → (p : ℤ) ∣ (r - k) * (r - s) →
      ¬ (p : ℤ) ∣ (s - k) * (s - r))
    (hmis : ((-1 : ZMod 4)) ^ (branchS ((r - k) * (r - s)).natAbs v) ≠ (-1) ^ (f / 2)) :
    False := by
  classical
  have hv : 0 < v := by omega
  obtain ⟨n₁, B₁, hMB₁, hspan₁, hinj₁⟩ := exists_kernel_basis (A - r • 1)
  obtain ⟨n₂, B₂, hMB₂, hspan₂, hinj₂⟩ := exists_kernel_basis (A - s • 1)
  -- N-matrix data
  have hN₁symm : ((A - k • 1) * (A - s • 1))ᵀ = (A - k • 1) * (A - s • 1) :=
    nmatrix_symm h.symm k s
  have hN₂symm : ((A - k • 1) * (A - r • 1))ᵀ = (A - k • 1) * (A - r • 1) :=
    nmatrix_symm h.symm k r
  have hMN₁ : (A - r • 1) * ((A - k • 1) * (A - s • 1)) = 0 := nodeR_ker h hsum hprod
  have hMN₂ : (A - s • 1) * ((A - k • 1) * (A - r • 1)) = 0 := nodeS_ker h hsum hprod
  have hNB₁ : ((A - k • 1) * (A - s • 1)) * B₁ = ((r - k) * (r - s)) • B₁ := by
    calc ((A - k • 1) * (A - s • 1)) * B₁
        = (A - k • 1) * ((A - s • 1) * B₁) := Matrix.mul_assoc _ _ _
    _ = (A - k • 1) * ((r - s) • B₁) := by rw [shift_mul hMB₁]
    _ = (r - s) • ((A - k • 1) * B₁) := Matrix.mul_smul _ _ _
    _ = (r - s) • ((r - k) • B₁) := by rw [shift_mul hMB₁]
    _ = ((r - k) * (r - s)) • B₁ := by rw [smul_smul, mul_comm]
  have hNB₂ : ((A - k • 1) * (A - r • 1)) * B₂ = ((s - k) * (s - r)) • B₂ := by
    calc ((A - k • 1) * (A - r • 1)) * B₂
        = (A - k • 1) * ((A - r • 1) * B₂) := Matrix.mul_assoc _ _ _
    _ = (A - k • 1) * ((s - r) • B₂) := by rw [shift_mul hMB₂]
    _ = (s - r) • ((A - k • 1) * B₂) := Matrix.mul_smul _ _ _
    _ = (s - r) • ((s - k) • B₂) := by rw [shift_mul hMB₂]
    _ = ((s - k) * (s - r)) • B₂ := by rw [smul_smul, mul_comm]
  -- determinant facts for the two Grams
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2c₁ : ¬ (2 : ℤ) ∣ (r - k) * (r - s) := by
    rcases hc₁odd with ⟨t, ht⟩
    rintro ⟨u, hu⟩
    omega
  have hD₁ndvd : ¬ (2 : ℤ) ∣ (B₁ᵀ * B₁).det :=
    gram_det_not_dvd 2 (A - r • 1) ((A - k • 1) * (A - s • 1)) B₁ ((r - k) * (r - s))
      hN₁symm hMN₁ hNB₁ hMB₁ hspan₁ hinj₁ h2c₁
  have hD₁odd : Odd (B₁ᵀ * B₁).det := by
    rcases Int.even_or_odd ((B₁ᵀ * B₁).det) with he | ho
    · exact absurd (by rcases he with ⟨t, ht⟩; exact ⟨t, by omega⟩ : (2 : ℤ) ∣ _) hD₁ndvd
    · exact ho
  have hD₁ne : (B₁ᵀ * B₁).det ≠ 0 := by
    intro h0
    rw [h0] at hD₁ndvd
    exact hD₁ndvd (dvd_zero _)
  have hD₂ne : (B₂ᵀ * B₂).det ≠ 0 :=
    gram_det_ne_zero (A - s • 1) ((A - k • 1) * (A - r • 1)) B₂ ((s - k) * (s - r))
      hN₂symm hMN₂ hNB₂ hMB₂ hspan₂ hinj₂ hc₂ne
  have hD₁pos : 0 < (B₁ᵀ * B₁).det := gram_det_pos B₁ hD₁ne
  -- counting, trace and pinning
  have hle := stack_card_le h hv hkr hks hrs hMB₁ hMB₂ hinj₁ hinj₂
  have hge := stack_card_ge h hsum hprod hkr hks hrs hspan₁ hspan₂
  have hcard : 1 + (n₁ + n₂) = v := le_antisymm hle hge
  have htrace := trace_identity h hkr hks hrs hMB₁ hMB₂ hD₁ne hD₂ne hcard
  have hsum2 : (n₁ : ℤ) + n₂ = (f : ℤ) + g := by
    exact_mod_cast (by omega : n₁ + n₂ = f + g)
  obtain ⟨hn₁, hn₂⟩ := pin_multiplicities hrs hsum2 htrace htr
  -- the Gram is symmetric with even diagonal and odd determinant: apply L6
  have hsymG : (B₁ᵀ * B₁).IsSymm := by
    show _ᵀ = _
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hdiagG : ∀ a, 2 ∣ (B₁ᵀ * B₁) a a := by
    intro a
    have hcol := eig_of_ker_col hMB₁ a
    have h2 := eigvec_norm_even h.symm h.diag hrodd _ hcol
    have h3 : (B₁ᵀ * B₁) a a = (fun i => B₁ i a) ⬝ᵥ (fun i => B₁ i a) := by
      simp [Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
    rw [h3]
    exact h2
  have hL6 := int_det_mod_four_of_symm_even_diag (B₁ᵀ * B₁) hsymG hdiagG hD₁odd
  -- the square identity
  have hgramCtC := stack_sq_gram h hkr hks hrs hMB₁ hMB₂
  have hsq : ∃ d : ℤ, d * d = (v : ℤ) * (B₁ᵀ * B₁).det * (B₂ᵀ * B₂).det := by
    have hEcard : Fintype.card (Fin 1 ⊕ (Fin n₁ ⊕ Fin n₂)) = v := by
      simpa [Fintype.card_sum] using hcard
    set E : (Fin 1 ⊕ (Fin n₁ ⊕ Fin n₂)) ≃ Fin v := Fintype.equivFinOfCardEq hEcard with hE
    refine ⟨((stackC B₁ B₂).submatrix id ⇑E.symm).det, ?_⟩
    have hgram : ((stackC B₁ B₂).submatrix id ⇑E.symm)ᵀ * ((stackC B₁ B₂).submatrix id ⇑E.symm)
        = ((stackC B₁ B₂)ᵀ * stackC B₁ B₂).submatrix ⇑E.symm ⇑E.symm := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id]
    calc ((stackC B₁ B₂).submatrix id ⇑E.symm).det * ((stackC B₁ B₂).submatrix id ⇑E.symm).det
        = (((stackC B₁ B₂).submatrix id ⇑E.symm)ᵀ
            * ((stackC B₁ B₂).submatrix id ⇑E.symm)).det := by
          rw [Matrix.det_mul, Matrix.det_transpose]
    _ = (v : ℤ) * (B₁ᵀ * B₁).det * (B₂ᵀ * B₂).det := by
      rw [hgram, Matrix.det_submatrix_equiv_self E.symm, hgramCtC,
        Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁]
      have hv1 : (Matrix.of fun _ _ => (v : ℤ) : Matrix (Fin 1) (Fin 1) ℤ).det = v := by simp
      rw [hv1]
      ring
  obtain ⟨d, hd⟩ := hsq
  have hdne : d ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hd
    exact (mul_ne_zero (mul_ne_zero (Int.natCast_ne_zero.mpr hv.ne') hD₁ne) hD₂ne) hd.symm
  -- sieve inputs
  have hvanish : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ ((r - k) * (r - s)).natAbs →
      ((B₁ᵀ * B₁).det.toNat).factorization p = 0 := by
    intro p hpp _ hnd
    haveI := Fact.mk hpp
    have hndZ : ¬ (p : ℤ) ∣ (r - k) * (r - s) := fun hdvd => hnd (int_dvd_iff_natAbs.mp hdvd)
    have hnD := gram_det_not_dvd p (A - r • 1) ((A - k • 1) * (A - s • 1)) B₁
      ((r - k) * (r - s)) hN₁symm hMN₁ hNB₁ hMB₁ hspan₁ hinj₁ hndZ
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdvd
    apply hnD
    have h1 : ((B₁ᵀ * B₁).det.toNat : ℤ) = (B₁ᵀ * B₁).det := Int.toNat_of_nonneg hD₁pos.le
    rw [← h1]
    exact Int.natCast_dvd_natCast.mpr hdvd
  have hparity : ∀ p : ℕ, p.Prime → p % 4 = 3 → p ∣ ((r - k) * (r - s)).natAbs →
      (((B₁ᵀ * B₁).det.toNat).factorization p) % 2 = (v.factorization p) % 2 := by
    intro p hpp hp3' hdvd
    haveI := Fact.mk hpp
    have hdvdZ : (p : ℤ) ∣ (r - k) * (r - s) := int_dvd_iff_natAbs.mpr hdvd
    have hnc₂ := hp3 p hpp hp3' hdvdZ
    have hnD₂ := gram_det_not_dvd p (A - s • 1) ((A - k • 1) * (A - r • 1)) B₂
      ((s - k) * (s - r)) hN₂symm hMN₂ hNB₂ hMB₂ hspan₂ hinj₂ hnc₂
    have hf₂0 : ((B₂ᵀ * B₂).det.natAbs).factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdvd2
      exact hnD₂ (int_dvd_iff_natAbs.mpr hdvd2)
    have hdnat : d.natAbs * d.natAbs
        = v * (B₁ᵀ * B₁).det.toNat * (B₂ᵀ * B₂).det.natAbs := by
      have h1 : (d * d).natAbs = ((v : ℤ) * (B₁ᵀ * B₁).det * (B₂ᵀ * B₂).det).natAbs := by
        rw [hd]
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at h1
      have h2 : (B₁ᵀ * B₁).det.natAbs = (B₁ᵀ * B₁).det.toNat := by omega
      rw [h2] at h1
      exact h1
    have hdn0 : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hdne
    have hD₁n0 : (B₁ᵀ * B₁).det.toNat ≠ 0 := by omega
    have hD₂n0 : (B₂ᵀ * B₂).det.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD₂ne
    have hfl : (d.natAbs * d.natAbs).factorization p
        = d.natAbs.factorization p + d.natAbs.factorization p := by
      rw [Nat.factorization_mul hdn0 hdn0]
      simp
    have hfr : (v * (B₁ᵀ * B₁).det.toNat * (B₂ᵀ * B₂).det.natAbs).factorization p
        = v.factorization p + ((B₁ᵀ * B₁).det.toNat).factorization p
          + ((B₂ᵀ * B₂).det.natAbs).factorization p := by
      rw [Nat.factorization_mul (mul_ne_zero hv.ne' hD₁n0) hD₂n0,
        Nat.factorization_mul hv.ne' hD₁n0]
      simp
    have hkey : d.natAbs.factorization p + d.natAbs.factorization p
        = v.factorization p + ((B₁ᵀ * B₁).det.toNat).factorization p
          + ((B₂ᵀ * B₂).det.natAbs).factorization p := by
      calc d.natAbs.factorization p + d.natAbs.factorization p
          = (d.natAbs * d.natAbs).factorization p := hfl.symm
      _ = (v * (B₁ᵀ * B₁).det.toNat * (B₂ᵀ * B₂).det.natAbs).factorization p := by
          rw [hdnat]
      _ = _ := hfr
    rw [hf₂0] at hkey
    omega
  -- the mod-4 double evaluation
  have hc₁n0 : ((r - k) * (r - s)).natAbs ≠ 0 := by
    rcases hc₁odd with ⟨t, ht⟩
    simp only [Int.natAbs_ne_zero]
    omega
  have hzval := int_odd_pos_zmod4 ((B₁ᵀ * B₁).det) hD₁pos hD₁odd
  have hsieve := oddPartExp_pow_eq_branchS ((B₁ᵀ * B₁).det.toNat) v
    ((r - k) * (r - s)).natAbs hc₁n0 hvanish hparity
  apply hmis
  calc ((-1 : ZMod 4)) ^ (branchS ((r - k) * (r - s)).natAbs v)
      = (-1) ^ (oddPartExp ((B₁ᵀ * B₁).det.toNat)) := hsieve.symm
  _ = ((B₁ᵀ * B₁).det : ZMod 4) := hzval.symm
  _ = (-1) ^ (f / 2) := by rw [← hn₁]; exact hL6.2

end SRGObstruction
