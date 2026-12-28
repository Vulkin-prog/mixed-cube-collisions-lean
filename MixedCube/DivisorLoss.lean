module

public import PrimeVariance.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Divisor losses on a polynomial range -/

namespace Collisions
open Finset Filter Real
open scoped Classical

@[expose] public section
noncomputable section

variable {ε X T : ℝ}

/-- The divisor loss is reserved simultaneously for all integers through X^20. -/
structure Budget (X T : ℝ) : Prop where
  scale : 1 ≤ X
  one : 1 ≤ T
  tau : ∀ n : ℕ, (n:ℝ) ≤ X^20 → (n.divisors.card:ℝ) ≤ T

theorem Budget.pos (h : Budget X T) : 0 < T := zero_lt_one.trans_le h.one

theorem budget_eventually (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, Budget X (X^ε) := by
  obtain ⟨B,hB,h⟩ := PrimeVariance.divisor_bound (δ := ε/40) (by positivity)
  have ht := tendsto_rpow_atTop (show 0 < ε/2 by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (eventually_ge_atTop B)] with x hx hb
  have hp := zero_lt_one.trans_le hx
  refine ⟨hx,Real.one_le_rpow hx he.le,fun n hn => ?_⟩
  by_cases hz : n = 0
  · simp only [hz,Nat.divisors_zero,card_empty,Nat.cast_zero]
    positivity
  have h1 := mul_le_mul hb (Real.rpow_le_rpow (by positivity) hn
    (by positivity : 0 ≤ ε/40)) (by positivity) (by linarith)
  refine (h n hz).trans (h1.trans_eq ?_)
  rw [← Real.rpow_natCast_mul hp.le,← Real.rpow_add hp]
  congr 1
  norm_num
  ring

theorem eventually_rpow_dominates (C : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ X : ℝ in atTop, C * X^a ≤ X^b := by
  filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_rpow_atTop (sub_pos.mpr hab)).eventually
    (eventually_ge_atTop C)] with x hx h
  rw [← le_div_iff₀ (by positivity),← Real.rpow_sub hx]
  exact h

end
end
end Collisions
