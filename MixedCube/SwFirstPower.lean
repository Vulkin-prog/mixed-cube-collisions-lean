module

public import MixedCube.SwControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # From the switched moment to a sum of absolute values -/

namespace Collisions.Switch
open Finset Real Filter Complements Sampling.Cubes Amplification
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open Progressions (Ambient Between)
open FreeNumerator (Segment Logs phase box upto cover cover_mem cover_pos mem_box circ
  phase_add phase_sub phase_neg phase_norm phase_nat_mul e_add e_sub e_neg e_std e_eq_of_mod e_zero norm_e ch)
open Complements.Central (tau Cover)
open Levels (Row)
variable {ι κ μ : Type*} {S T S₀ : Finset ι} {I J R₀ : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z : ℝ}
    {q r c d v u w p i j k l m n b g e f a o : ℕ} {a₁ a₂ k₁ k₂ o₁ o₂ : ℤ}
    {i₁ i₂ d₁ d₂ n₁ n₂ l₁ l₂ t₁ t₂ e₁ e₂ b₁ b₂ : ℕ}
    {α β : ℕ → ℂ} {f₀ : ι → ℕ} {a₀ : ι → ℂ} {p₁ p₂ : ℕ × ℕ} {S₂ S₃ : Finset (ℕ × ℕ)}
    {x₀ y₀ : (ZMod q)ˣ} {z₀ : ZMod q}
open Pairs (peak peak_near peak_nonneg)
open FreeNumerator (ch_std ch_int ch_add ch_sub ch_zero ch_norm ch_neg)
variable {e₀ v₀ u₀ w₀ d₀ m₀ n₀ j₀ r₀ l₀ : ℕ} {a₃ a₄ : ℤ}
variable {i₀ b₀ p₀ u₁ u₂ k₀ c₀ t₀ : ℕ} {a₅ o₃ : ℤ}
open Levels (Scope Survey JRange DenRange Bench Crossing Regime Budget ppm step pulse jHigh
  ppm_pos ppm_small kernel klo active active_iff weight cutoff weight_nn weight_dyad freq rational
  duet duet_one chord sum_price)
open Erdos287
variable {s₁ s₂ s₃ t₃ γ θ₀ ξ₀ h₀ z₁ σ ρ Y₀ N₁ P₀ Q₀ L₀ M₀ : ℝ}
variable {I₁ I₂ : Finset ℕ} {l' z' : ℝ} {k₃ k₄ : ℤ} {minus : Bool}
variable {A₀ : ℕ × ℕ → ℂ} {χ₀ : ℕ → ℕ → ℂ}
variable {E₀ L₁ : Finset ℕ}
variable {S₄ : ℕ → Finset (ℕ × ℕ)} {A₄ : ℕ → ℕ × ℕ → ℂ}

theorem reciprocal_cs (hr : 0 ≤ R) (f : ℕ → ℝ) :
    (∑ r ∈ upto R, f r)^2 ≤ (∑ r ∈ upto R, (r:ℝ)⁻¹) * ∑ r ∈ upto R, (r:ℝ)*(f r)^2 := by
  let u (r : ℕ) := (√(r:ℝ))⁻¹
  let v (r : ℕ) := √(r:ℝ)*f r
  have hh (r : ℕ) (hi : r ∈ upto R) : 0 < (r:ℝ) := by
    exact_mod_cast ((FreeNumerator.mem_upto hr).mp hi).1
  refine le_trans (le_of_eq ?_) ((sum_mul_sq_le_sq_mul_sq (upto R) u v).trans_eq ?_)
  · exact congrArg (· ^2) (sum_congr rfl fun r h =>
      (inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (hh r h)).ne' (f r)).symm)
  simp only [u,v,inv_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]

namespace Deck
variable (h : Deck X ε ξ s l' C K L R H E w t₂ a₁)
include h


theorem first_power (hi : Row H I) (hs : ∀ r ∈ upto R, ∀ p ∈ S₄ r, Allowed E L b r p)
    (ha : ∀ r ∈ upto R, ∀ p ∈ S₄ r, ‖A₄ r p‖ ≤ 1) (o t : ℤ) :
    ∑ r ∈ upto R, ∑ z ∈ sheet C K w r, ‖piece I (S₄ r) (A₄ r) b w r o a₁ t z.1 z.2‖ ≤
      X^(2*s-1500*ξ) := by
  have hp := h.xp
  have hc := h.cp
  have hk := h.kp
  have hr : R ≤ 2*X := by linarith [h.top h.rSize (by linarith [h.stop])]
  have hh := h.fine.logs.harmonic hr
  have ht := mul_le_mul_of_nonneg_left (h.weighted hi hs ha o t) (show 0 ≤ 32*C*K by positivity)
  have he := h.fine.fix (c:=32) (by norm_num) (by norm_num)
  have hb := (h.pow ε).mul (((he.mul h.modSize.high hp).mul h.kSize.high hp).mul
    (h.pow (2*s+l'-3300*ξ)) hp) hp
  apply le_of_sq_le_sq _ (by positivity)
  rw [← Real.rpow_mul_natCast hp.le]
  refine (reciprocal_cs h.rSize.nn _).trans ((mul_le_mul hh (le_trans ?_ ht)
    (by positivity) (by positivity)).trans (hb.weaken h.one ?_).le)
  · rw [mul_sum]
    exact sum_le_sum fun r _ => by
      rw [mul_left_comm (32*C*K)]
      exact mul_le_mul_of_nonneg_left (h.plain (wheel_pos R E h.wp) _ _) (by positivity)
  push_cast
  linarith [h.slack,h.gap]
end Deck

end
end
end Collisions.Switch
