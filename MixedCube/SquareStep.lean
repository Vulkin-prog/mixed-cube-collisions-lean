module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Int.ModEq
public import Mathlib.Analysis.Real.Sqrt

/-! # The least modulus whose square is divisible by q -/

namespace Collisions.Fibre
open Finset
open scoped Classical

@[expose] public section
noncomputable section

variable {q d e : ℕ}

/-- The ceiling of half of every prime exponent. -/
def half (q : ℕ) := Finsupp.mapRange (fun k : ℕ => (k+1)/2) rfl q.factorization

/-- This is the modulus denoted by Q_* in Lemma 2.2. -/
def step (q : ℕ) : ℕ := (half q).prod (· ^ ·)

theorem half_le (q : ℕ) : half q ≤ q.factorization := by
  intro p
  rw [half,Finsupp.mapRange_apply]
  omega

theorem step_dvd (q : ℕ) : step q ∣ q :=
  Nat.prod_pow_dvd_of_le_factorization (half_le q)

theorem step_pos (hq : 0 < q) : 0 < step q := Nat.pos_of_dvd_of_pos (step_dvd _) hq

theorem step_factors (q p : ℕ) : (step q).factorization p = (q.factorization p+1)/2 := by
  rw [step,Nat.factorization_prod_pow_eq_self_of_le_factorization (half_le q)]
  rfl

theorem step_dvd_iff (hq : 0 < q) : step q ∣ d ↔ q ∣ d^2 := by
  by_cases hd : d = 0
  · simp [hd]
  rw [← Nat.factorization_le_iff_dvd (step_pos hq).ne' hd,
    ← Nat.factorization_le_iff_dvd hq.ne' (pow_ne_zero _ hd),Finsupp.le_def,
    Finsupp.le_def,Nat.factorization_pow]
  apply forall_congr'
  intro p
  rw [step_factors,smul_apply,smul_eq_mul]
  omega

theorem step_ge (hq : 0 < q) : Real.sqrt q ≤ step q := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  exact_mod_cast Nat.le_of_dvd (pow_pos (step_pos hq) 2)
    ((step_dvd_iff hq).mp (dvd_refl _))

theorem step_lcm (hq : 0 < q) (h : d*e = q) : step q ∣ d.lcm e :=
  (step_dvd_iff hq).mpr (by
    rw [← h,sq]
    exact mul_dvd_mul (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_right ..))

end
end
end Collisions.Fibre
