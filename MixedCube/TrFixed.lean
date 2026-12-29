module

public import MixedCube.TrPrimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The fixed signed numerator in the abstract -/

namespace Collisions.Transfer
open Finset Real Filter Progressions
open scoped Classical

@[expose] public section
noncomputable section

open FreeNumerator (upto mem_upto upto_pos)
variable {η ε γ δ σ X Q U B s t y : ℝ} {a : ℤ} {q c : ℕ}

/-- Sum of the maximal prime count errors for a fixed signed numerator. -/
def fixed (X η : ℝ) (a : ℤ) :=
  ∑ q ∈ upto (level X η) with IsCoprime ((q:ℕ):ℤ) a,
    ⨆ y : Set.Icc (0:ℝ) X, piDiscrepancy 0 y q (a:ZMod q).val

theorem signed_class (hq : 0 < q) (ha : a ≠ 0) (hu : 1 ≤ U) (hb : (a.natAbs:ℝ) ≤ U)
    (hc : IsCoprime (q:ℤ) a) : (a:ZMod q).val ∈ Classes q U := by
  let : NeZero q := ⟨hq.ne'⟩
  refine mem_classes.mpr ⟨ZMod.val_lt _,(ZMod.isUnit_iff_coprime _ _).mp ?_,
    1,a,1,one_dvd _,by decide,by simpa using hu,⟨ha,hb,by decide,by simpa using hu⟩,?_⟩
  · rw [ZMod.natCast_zmod_val,ZMod.isUnit_intCast_iff_isCoprime]
    exact hc
  rw [Nat.div_one]
  exact ⟨Nat.coprime_one_left _,by simp⟩

theorem Control.fixed (h : Control X (level X η) U B piError) (hx : 0 ≤ X)
    (ha : a ≠ 0) (hu : 1 ≤ U) (hb : (a.natAbs:ℝ) ≤ U) : fixed X η a ≤ B := by
  obtain ⟨E,hn,hs,hh⟩ := h
  let : Nonempty (Set.Icc (0:ℝ) X) := ⟨0,le_rfl,hx⟩
  refine le_trans (sum_le_sum ?_) ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun q hq _ => hn q hq)).trans hs)
  intro q hq
  obtain ⟨hq,hc⟩ := mem_filter.mp hq
  refine ciSup_le fun y => ?_
  have hi := hh q hq _ (signed_class (upto_pos hq) ha hu hb hc) y y.2.1 y.2.2
  simpa only [piError,Complex.norm_real,Real.norm_eq_abs,piDiscrepancy,cells,
    Nat.floor_zero,FreeNumerator.upto] using hi

/-- An eventual power saving uniform for all small nonzero numerators. -/
theorem signed_power (hl : 0 < η) (hu : η < 1/19200) :
    ∃ γ σ : ℝ, 0 < γ ∧ 0 < σ ∧ ∀ᶠ X : ℝ in atTop,
      ∀ a : ℤ, a ≠ 0 → (a.natAbs:ℝ) ≤ X^γ → fixed X η a ≤ X^(1-σ) := by
  obtain ⟨γ,σ,hg,hs,h⟩ := pi_saving hl hu
  refine ⟨γ,σ,hg,hs,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with X hh hx a ha hb
  exact hh.fixed (zero_le_one.trans hx) ha (Real.one_le_rpow hx hg.le) hb

/-- Fixed-numerator estimate with arbitrary logarithmic saving. -/
theorem fixed_prime (hl : 0 < η) (hu : η < 1/19200) (ha : a ≠ 0) :
    ∀ᶠ X : ℝ in atTop, fixed X η a ≤ X / (Real.log X)^B := by
  obtain ⟨γ,σ,hg,hs,h⟩ := signed_power hl hu
  filter_upwards [h,EHWindow.power_beats_log hs 1 B,
    (tendsto_rpow_atTop hg).eventually (eventually_ge_atTop (a.natAbs:ℝ)),
    eventually_gt_atTop (1:ℝ)] with X hh hb hu' hx
  have hp := zero_lt_one.trans hx
  rw [one_mul] at hb
  exact (hh a ha hu').trans (by
    rw [Real.rpow_sub hp,Real.rpow_one]
    exact div_le_div_of_nonneg_left hp.le (by have := Real.log_pos hx;positivity) hb)

end
end
end Collisions.Transfer
