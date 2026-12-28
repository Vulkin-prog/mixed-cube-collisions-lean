module

public import MixedCube.LayerGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Uniform parameter budgets for all comparable grid periods -/

namespace Collisions.Pairs
open Finset Graph Filter
open scoped Classical

@[expose] public section
noncomputable section

variable {M N A B T V b : ℝ} {S : Finset ℤ} {E : Finset Edge} {p : ℕ}
  {f g : ℤ → ℝ} {i : ℚ} {x : Edge → ℚ}


variable {X C u : ℝ}

/-- The fixed comparison constant for the grid period. -/
def Comparable (X C : ℝ) (p : ℕ) := (p:ℝ) ≤ C*X ∧ X ≤ C*p

theorem eventual_parameters (hc : 1 ≤ C) (hu : 0 < u) :
    ∀ᶠ X : ℝ in atTop, ∀ (M N A B : ℝ) (p : ℕ), X = M*N → 1 ≤ M → 1 ≤ N →
      1 ≤ A → A ≤ X → 1 ≤ B → 32*B < X → Comparable X C p → Parameters M N A B (X^u) p := by
  filter_upwards [budget_eventually hu,layers_eventually hu,
    (tendsto_rpow_atTop hu).eventually (eventually_ge_atTop (max C (10^24))),
    log_cost hu (1+Real.log C),eventually_ge_atTop C] with
    x hb hl ht ho hx M N A B p he hm hn ha hax hB hy hp
  have hc' := zero_lt_one.trans_le hc
  have hpx := zero_lt_one.trans_le hb.scale
  have hcp : C ≤ x^u := (le_max_left ..).trans ht
  have hpp : (0:ℝ) < p := pos_of_mul_pos_right (hpx.trans_le hp.2) hc'.le
  refine ⟨hm,hn,ha,hax.trans_eq he,hy.trans_eq he,hB,(le_max_right ..).trans ht,
    by exact_mod_cast hpp,?_,?_,?_,?_,he ▸ hb,he ▸ hl⟩
  · rw [← he]; exact hp.1.trans (mul_le_mul_of_nonneg_right hcp hpx.le)
  · rw [← he]; exact hp.2.trans (mul_le_mul_of_nonneg_right hcp hpp.le)
  · have hh := Real.log_le_log hpp hp.1
    rw [Real.log_mul hc'.ne' hpx.ne'] at hh
    linarith
  · rw [← he]
    exact hp.1.trans ((mul_le_mul_of_nonneg_right hx hpx.le).trans (by
      rw [← sq];exact pow_le_pow_right₀ hb.scale (by decide)))

end
end
end Collisions.Pairs
