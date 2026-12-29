module

public import MixedCube.ArcPeriods
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Paying for arcs and exceptional edges separately -/

namespace Collisions.Packing
open Finset Real Filter
open scoped Classical

@[expose] public section
noncomputable section

variable {X ε γ δ C u : ℝ} {w : Layout}

theorem cost_arcs (s : Scaled w X u) (hc : 256*C ≤ X^(2*u-δ))
    (R : Finset ℝ) (hr : (R.card:ℝ) ≤ C*X^δ/(1/16)^2) :
    (R.card:ℝ) ≤ (w.t:ℝ)^2 := by
  have hp := zero_lt_one.trans_le s.start
  have ht : X^u ≤ (w.t:ℝ) := by linarith [s.lower,Real.rpow_pos_of_pos hp u]
  refine hr.trans (le_trans ?_ (pow_le_pow_left₀ (by positivity) ht 2))
  rw [← Real.rpow_mul_natCast hp.le, Nat.cast_ofNat,mul_comm u]
  rw [Real.rpow_sub hp,le_div_iff₀ (by positivity)] at hc
  field_simp
  linarith only [hc]

theorem cost_edges (s : Scaled w X u) (hc : 0 < C) (h : 17*C < X^(γ-u)) :
    C*((1/16)/X^γ*w.M^2) < (w.t:ℝ)^3*w.B^2 := by
  have hp := zero_lt_one.trans_le s.start
  have ht := w.ht
  have hb := w.hB
  have ha : C*w.t < X^γ := by
    rw [Real.rpow_sub hp,lt_div_iff₀ (by positivity)] at h
    linarith [mul_le_mul_of_nonneg_left s.upper hc.le]
  rw [Layout.size]
  field_simp
  nlinarith only [ha]

/-- The positive box already rules out every saving exponent greater
than δ/2, even allowing an arbitrary fixed constant in both budgets. -/
theorem positive_loss (s : Scaled w X u) (hn : w.n = 1) (hx : (w.denom:ℝ) < X)
    (hc : 0 < C) (ha : 256*C ≤ X^(2*u-δ)) (he : 17*C < X^(γ-u))
    (R : Finset ℝ) (hr : (R.card:ℝ) ≤ C*X^δ/(1/16)^2) :
    C*((1/16)/X^γ*w.M^2) < (w.missed 1 X R).card := by
  have h := Layout.obstruction hx 1 R
  rw [hn,Nat.cast_one] at h
  have h1 := mul_le_mul_of_nonneg_right (cost_arcs s ha R hr)
    (show (0:ℝ) ≤ 4*w.t*w.B^2 by positivity)
  exact (cost_edges s hc he).trans_le (by linarith only [h,h1])

/-- With density fixed to 1/16, rounding t up from 16X^γ is harmless
for any constant strictly below 33/16 in the exception bound. -/
theorem signed_loss (s : Scaled w X γ) (hn : w.n = 12) (hx : (w.denom:ℝ) < X)
    (hc : 0 < C) (h : C/(33-16*C) < X^γ) (hu : C < 33/16) (o : ℤ)
    (R : Finset ℝ) (hr : (R.card:ℝ) ≤ 4*X^(2*γ)/(1/16)^2) :
    C*((1/16)/X^γ*w.M^2) < (w.missed o X R).card := by
  have hp := zero_lt_one.trans_le s.start
  have h1 : X^(2*γ) = (X^γ)^2 := by
    rw [mul_comm,← Real.rpow_mul_natCast hp.le,Nat.cast_ofNat]
  have h2 : (R.card:ℝ) ≤ 4*(w.t:ℝ)^2 := by
    have H := pow_le_pow_left₀ (by positivity) s.lower 2
    rw [h1] at hr
    refine hr.trans ?_
    field_simp
    linarith
  have ht := w.ht
  have hb := w.hB
  have e : C*w.t < 33*X^γ := by
    rw [div_lt_iff₀ (by linarith)] at h
    linarith only [h,mul_lt_mul_of_pos_left s.rounded hc]
  refine lt_of_lt_of_le ?_ (Layout.endpoint_bound hn hx o R h2)
  rw [Layout.size]
  field_simp
  nlinarith only [e]

end
end
end Collisions.Packing
