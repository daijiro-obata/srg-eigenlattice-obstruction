/-
Helper lemmas for instantiating `branchD_core`.

(P8) depends only on `r - s`: the common prime divisors of `c₁ = (r-k)(r-s)`
and `c₂ = (s-k)(s-r)` are exactly the prime divisors of `r - s`.
Over the whole v ≤ 1300 table, `|r-s|` is a prime power `q^a` with `q ≡ 1 (mod 4)`
(13, 17, 29, 37, 41, 5^2, 53), so (P8) is automatic.
-/
import SRG_Main
import Mathlib.Data.Nat.Prime.Int

open Matrix

namespace SRGObstruction

/-- (P8) reduces to a statement about `r - s`. -/
theorem hp3_of_rs {r s k : ℤ}
    (hrs : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p : ℤ) ∣ (r - s)) :
    ∀ p : ℕ, p.Prime → p % 4 = 3 → (p : ℤ) ∣ (r - k) * (r - s) →
      ¬ (p : ℤ) ∣ (s - k) * (s - r) := by
  intro p hp h3 h1 h2
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnrs : ¬ (p : ℤ) ∣ (r - s) := hrs p hp h3
  have hnsr : ¬ (p : ℤ) ∣ (s - r) := by
    intro hd
    refine hnrs ?_
    have := dvd_neg.mpr hd
    simpa using this
  have hrk : (p : ℤ) ∣ (r - k) := (hpZ.dvd_mul.mp h1).resolve_right hnrs
  have hsk : (p : ℤ) ∣ (s - k) := (hpZ.dvd_mul.mp h2).resolve_right hnsr
  refine hnrs ?_
  have := dvd_sub hrk hsk
  simpa using this

/-- If `|n| = q ^ a` with `q` prime and `q ≡ 1 (mod 4)`, no prime `≡ 3 (mod 4)` divides `n`. -/
theorem no3_dvd_of_primePow {n : ℤ} {q a : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (hn : n.natAbs = q ^ a) :
    ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p : ℤ) ∣ n := by
  intro p hp h3 hdvd
  have hnat : p ∣ n.natAbs := int_dvd_iff_natAbs.mp hdvd
  rw [hn] at hnat
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hnat)
  omega

end SRGObstruction
