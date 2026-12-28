module

public import MixedCube.GraphScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Translating the two density conditions to finite power margins -/

namespace Collisions.Graph
open Finset Complements Complements.Rows Filter
open scoped Classical

@[expose] public section
noncomputable section

variable {ε u X M N R ρ : ℝ}

/-- The density hypothesis of Theorem 1.1 in the paper. -/
def Dense (X M ε ρ : ℝ) :=
  X^ε * max (M^(-(1:ℝ)/4)) (X^(-(1:ℝ)/20)) ≤ ρ

theorem log_cost (hu : 0 < u) (C : ℝ) :
    ∀ᶠ X : ℝ in atTop, C+Real.log X ≤ X^u := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop hu).eventually (eventually_ge_atTop (2*C)),
    (isLittleO_log_rpow_atTop hu).bound (show 0 < (1:ℝ)/2 by norm_num)] with x hx h1 h2
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hx u)] at h2
  linarith [le_abs_self (Real.log x)]

theorem density_power (hx : 0 < X) (hm : 0 < M) (hr : 0 < ρ)
    (n : ℕ) (hn : 0 < n) (h : X^ε*M^(-(1:ℝ)/n) ≤ ρ) :
    (X^ε)^n*(1/ρ)^n ≤ M := by
  rw [neg_div,Real.rpow_neg hm.le,← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm ρ,
    ← div_le_iff₀ hr] at h
  have he := pow_le_pow_left₀ (by positivity) h n
  rw [← Real.rpow_mul_natCast hm.le,one_div_mul_cancel (by positivity : (n:ℝ) ≠ 0),
    Real.rpow_one] at he
  rwa [← mul_pow,mul_one_div]

theorem margins (hx : 1 ≤ X) (hm : 1 ≤ M) (hr : 0 < ρ) (hd : Dense X M ε ρ) (hu0 : 0 < u) (hu : 1024*u ≤ ε) :
    (X^u)^2048*(1/ρ)^4 ≤ M ∧ (X^u)^4096*(1/ρ)^20 ≤ X := by
  have hp := zero_lt_one.trans_le hx
  have h1 := density_power hp (zero_lt_one.trans_le hm) hr 4 (by decide)
    ((mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity : 0 ≤ X^ε)).trans hd)
  have h2 := density_power hp hp hr 20 (by decide)
    ((mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity : 0 ≤ X^ε)).trans hd)
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h1
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num;linarith)
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h2
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num;linarith)

theorem eventual_scale (hp : 0 < u) (hu : 1024*u ≤ ε) :
    ∀ᶠ X : ℝ in atTop, ∀ M N ρ : ℝ, X = M*N → 1 ≤ M → M ≤ N →
      0 < ρ → ρ ≤ 1 → Dense X M ε ρ → Scale M N (1/ρ) (X^u) := by
  filter_upwards [budget_eventually hp,(tendsto_rpow_atTop hp).eventually
    (eventually_ge_atTop (10^24:ℝ)),log_cost hp (1+Real.log 8)] with
    x hb ht hl M N r he hm hn hr hu' hd
  have hx := zero_lt_one.trans_le hb.scale
  have hm' := zero_lt_one.trans_le hm
  obtain ⟨hl',hh⟩ := margins hb.scale hm hr hd hp hu
  refine ⟨ht,(one_le_div hr).mpr hu',hn,hl',?_,hh.trans_eq he,he ▸ hb,?_⟩
  · apply le_of_sq_le_sq _ (hm'.trans_le hn).le
    rw [mul_pow,← pow_mul,← pow_mul]
    exact hh.trans (he.trans_le (by rw [sq];exact mul_le_mul_of_nonneg_right hn (by linarith)))
  · rw [Real.log_mul (by norm_num) hm'.ne']
    have hv : M ≤ x := he.symm ▸ le_mul_of_one_le_right hm'.le (hm.trans hn)
    linarith [Real.log_le_log hm' hv]

end
end
end Collisions.Graph
