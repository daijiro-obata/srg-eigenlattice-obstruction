/-
mod-4 value of a positive odd integer from its factorization:
`D ≡ (-1)^(Σ_{p ≡ 3 (4)} v_p(D)) (mod 4)`, and the sieve transfer to `branchS`.
-/
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

open Finset

namespace SRGObstruction

/-- Sum of the exponents of the primes `≡ 3 (mod 4)` in the factorization. -/
def oddPartExp (D : ℕ) : ℕ := D.factorization.sum fun p e => if p % 4 = 3 then e else 0

/-- The sieve sum: exponents of `V` at primes `≡ 3 (mod 4)` dividing `c`. -/
def branchS (c V : ℕ) : ℕ :=
  ∑ p ∈ c.primeFactors.filter (fun p => p % 4 = 3), V.factorization p

lemma oddPartExp_one : oddPartExp 1 = 0 := by
  simp [oddPartExp, Nat.factorization_one]

lemma oddPartExp_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    oddPartExp (a * b) = oddPartExp a + oddPartExp b := by
  unfold oddPartExp
  rw [Nat.factorization_mul ha hb, Finsupp.sum_add_index']
  · intro p
    simp
  · intro p e₁ e₂
    split <;> simp

lemma oddPartExp_prime {p : ℕ} (hp : p.Prime) :
    oddPartExp p = if p % 4 = 3 then 1 else 0 := by
  unfold oddPartExp
  rw [hp.factorization, Finsupp.sum_single_index]
  simp

/-- `(-1)^e` in `ZMod 4` depends only on `e % 2`. -/
lemma neg_one_pow_congr {e f : ℕ} (h : e % 2 = f % 2) :
    ((-1 : ZMod 4)) ^ e = (-1) ^ f := by
  have h2 : ((-1 : ZMod 4)) ^ 2 = 1 := by decide
  conv_lhs => rw [← Nat.div_add_mod e 2]
  conv_rhs => rw [← Nat.div_add_mod f 2]
  rw [pow_add, pow_add, pow_mul, pow_mul, h, h2, one_pow, one_pow]

/-- A positive odd natural is `(-1)^(oddPartExp D)` mod 4. -/
theorem odd_natCast_zmod4 : ∀ D : ℕ, 0 < D → Odd D →
    ((D : ZMod 4)) = (-1) ^ (oddPartExp D) := by
  intro D
  induction D using Nat.strong_induction_on with
  | _ D IH =>
    intro hD0 hDodd
    rcases eq_or_ne D 1 with rfl | hD1
    · simp [oddPartExp_one]
    · have hpp : D.minFac.Prime := Nat.minFac_prime hD1
      have hpd : D.minFac ∣ D := Nat.minFac_dvd D
      have hDe : D = D.minFac * (D / D.minFac) := (Nat.mul_div_cancel' hpd).symm
      have hD'0 : 0 < D / D.minFac := Nat.div_pos (Nat.le_of_dvd hD0 hpd) hpp.pos
      have hD'lt : D / D.minFac < D := Nat.div_lt_self hD0 hpp.one_lt
      have hD'odd : Odd (D / D.minFac) := by
        by_contra hev
        rw [Nat.not_odd_iff_even] at hev
        have heD : Even D := by
          rw [hDe]
          exact hev.mul_left _
        exact (Nat.not_odd_iff_even.mpr heD) hDodd
      have hpodd : Odd D.minFac := by
        by_contra hev
        rw [Nat.not_odd_iff_even] at hev
        have heD : Even D := by
          rw [hDe]
          exact hev.mul_right _
        exact (Nat.not_odd_iff_even.mpr heD) hDodd
      have hpmod : D.minFac % 4 = 1 ∨ D.minFac % 4 = 3 := by
        have h1 : D.minFac % 2 = 1 := Nat.odd_iff.mp hpodd
        have h2 : D.minFac % 4 % 2 = D.minFac % 2 := Nat.mod_mod_of_dvd _ (by decide)
        omega
      have hIH := IH _ hD'lt hD'0 hD'odd
      have hcast : ((D : ℕ) : ZMod 4)
          = ((D.minFac : ZMod 4)) * (((D / D.minFac : ℕ)) : ZMod 4) := by
        conv_lhs => rw [hDe]
        rw [Nat.cast_mul]
      have hexp : oddPartExp D = oddPartExp D.minFac + oddPartExp (D / D.minFac) := by
        conv_lhs => rw [hDe]
        exact oddPartExp_mul hpp.pos.ne' hD'0.ne'
      rcases hpmod with h1 | h3
      · have hp1 : ((D.minFac : ℕ) : ZMod 4) = 1 := by
          rw [← ZMod.natCast_mod D.minFac 4, h1]
          decide
        rw [hcast, hp1, one_mul, hIH, hexp, oddPartExp_prime hpp, if_neg (by omega), zero_add]
      · have hp3 : ((D.minFac : ℕ) : ZMod 4) = -1 := by
          rw [← ZMod.natCast_mod D.minFac 4, h3]
          decide
        rw [hcast, hp3, hIH, hexp, oddPartExp_prime hpp, if_pos h3, add_comm, pow_add, pow_one]
        ring

/-- ℤ-version for positive odd integers. -/
theorem int_odd_pos_zmod4 (D : ℤ) (hD0 : 0 < D) (hDodd : Odd D) :
    ((D : ZMod 4)) = (-1) ^ (oddPartExp D.toNat) := by
  have hDn : ((D.toNat : ℕ) : ℤ) = D := Int.toNat_of_nonneg hD0.le
  have hodd : Odd D.toNat := by
    rcases hDodd with ⟨t, ht⟩
    refine ⟨t.toNat, ?_⟩
    omega
  have h0 : 0 < D.toNat := by omega
  calc ((D : ZMod 4)) = (((D.toNat : ℕ) : ℤ) : ZMod 4) := by rw [hDn]
  _ = ((D.toNat : ℕ) : ZMod 4) := by rw [Int.cast_natCast]
  _ = _ := odd_natCast_zmod4 D.toNat h0 hodd

/-- The sieve: transfer the exponent sum to `branchS` under vanishing and parity control. -/
theorem oddPartExp_pow_eq_branchS (D₁ V c₁ : ℕ) (hc₁ : c₁ ≠ 0)
    (hvanish : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ c₁ → D₁.factorization p = 0)
    (hparity : ∀ p : ℕ, p.Prime → p % 4 = 3 → p ∣ c₁ →
      (D₁.factorization p) % 2 = (V.factorization p) % 2) :
    ((-1 : ZMod 4)) ^ (oddPartExp D₁) = (-1) ^ (branchS c₁ V) := by
  have h1 : oddPartExp D₁
      = ∑ p ∈ D₁.factorization.support.filter (fun p => p % 4 = 3), D₁.factorization p := by
    unfold oddPartExp
    rw [Finset.sum_filter]
    rfl
  have hsubset : D₁.factorization.support.filter (fun p => p % 4 = 3)
      ⊆ c₁.primeFactors.filter (fun p => p % 4 = 3) := by
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    obtain ⟨hps, h3⟩ := hp
    have hfne : D₁.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hps
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by
      rw [← Nat.support_factorization]
      exact hps)
    have hdvd : p ∣ c₁ := by
      by_contra hnd
      exact hfne (hvanish p hpp h3 hnd)
    exact ⟨Nat.mem_primeFactors.mpr ⟨hpp, hdvd, hc₁⟩, h3⟩
  have h2 : ∑ p ∈ D₁.factorization.support.filter (fun p => p % 4 = 3), D₁.factorization p
      = ∑ p ∈ c₁.primeFactors.filter (fun p => p % 4 = 3), D₁.factorization p := by
    refine Finset.sum_subset hsubset ?_
    intro p hp hnp
    simp only [Finset.mem_filter] at hp hnp
    have hns : p ∉ D₁.factorization.support := fun hs => hnp ⟨hs, hp.2⟩
    exact Finsupp.notMem_support_iff.mp hns
  rw [h1, h2]
  apply neg_one_pow_congr
  unfold branchS
  rw [Finset.sum_nat_mod, Finset.sum_nat_mod
    (c₁.primeFactors.filter (fun p => p % 4 = 3)) 2 (fun p => V.factorization p)]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [Finset.mem_filter] at hp
  have hpp := Nat.prime_of_mem_primeFactors hp.1
  have hpd := Nat.dvd_of_mem_primeFactors hp.1
  exact hparity p hpp hp.2 hpd

end SRGObstruction
