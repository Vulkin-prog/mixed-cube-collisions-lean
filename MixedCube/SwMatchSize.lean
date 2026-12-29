module

public import MixedCube.SwMatchup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Measuring the common factor on the original interval scale -/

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
namespace Matchup
variable {j₁ : Joint e₁ e₂ l₁ l₂}
variable (h : Matchup X ε ξ s l' C K L R H E w t₂ a₁ r j₁)
include h
theorem gt : ∃ z : ℝ, X^z = j₁.g * (t₂:ℝ) := by
  have hp := j₁.gp
  have ht := h.tp
  exact ⟨Real.logb X (j₁.g * (t₂:ℝ)),Real.rpow_logb h.xp (by linarith [h.large] : X ≠ 1)
    (by positivity : 0 < (j₁.g:ℝ)*t₂)⟩

theorem regime (hz : X^z' = j₁.g * (t₂:ℝ)) : Regime s l' z' := by
  have hx : 1 < X := by linarith [h.large]
  have h₀ : 0 ≤ z' := by
    apply (Real.rpow_le_rpow_left_iff hx).mp
    rw [hz,Real.rpow_zero]
    exact_mod_cast Nat.mul_pos j₁.gp h.tp
  have h₁ : z' ≤ l'+ppm := by
    apply (Real.rpow_le_rpow_left_iff hx).mp
    rw [hz,Real.rpow_add h.xp,← h.side]
    have hg : (j₁.g:ℝ) ≤ 2*L := (Nat.cast_le.mpr ((Nat.le_mul_of_pos_right _ j₁.up).trans_eq
      j₁.lLeft.symm)).trans (boxed h.lp.le h.leftL).2
    have := h.lp
    exact (mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg _)).trans (by
      nlinarith [mul_le_mul_of_nonneg_left h.two (by positivity : 0 ≤ L*t₂)])
  exact { h.toRegime with gcd := h₀, gcdHigh := h₁ }

theorem side_band (hz : X^z' = j₁.g * (t₂:ℝ))
    (hl : l ∈ box L) (hu : l = j₁.g*u) : Between X u (l'-z') (l'-z'+ppm) := by
  have hx := h.xp
  have hp := j₁.gp
  have ht := h.tp
  obtain ⟨h₁,h₂⟩ := (mem_box h.lp.le).mp hl
  have hy : (l:ℝ)*t₂ = (u:ℝ)*X^z' := by rw [hz,hu,Nat.cast_mul];ring
  have hw := (mul_le_mul_of_nonneg_right h₁.le (Nat.cast_nonneg (α:=ℝ) t₂))
  rw [h.side,hy] at hw
  refine ⟨by rw [Real.rpow_sub hx,div_le_iff₀ (by positivity)]; exact hw,by positivity,?_⟩
  rw [show l'-z'+ppm = l'+ppm-z' by ring,Real.rpow_sub hx,le_div_iff₀ (by positivity),
    Real.rpow_add hx,← hy,← h.side]
  have := h.lp
  exact (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _)).trans (by
    nlinarith [mul_le_mul_of_nonneg_left h.two (by positivity : 0 ≤ L*t₂)])

theorem gband (hz : X^z' = j₁.g * (t₂:ℝ)) : Between X (j₁.g:ℝ) (z'-60*ξ) z' := by
  have he : (1:ℝ) ≤ t₂ := by exact_mod_cast h.tp
  refine ⟨?_,by positivity,by rw [hz];nlinarith⟩
  rw [Real.rpow_sub h.xp,div_le_iff₀ (Real.rpow_pos_of_pos h.xp _),hz]
  exact mul_le_mul_of_nonneg_left h.tSize.le (by positivity)

end Matchup

end
end
end Collisions.Switch
