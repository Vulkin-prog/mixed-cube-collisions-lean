module

public import MixedCube.SwMatchPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The savings for equal and unequal products use different scales -/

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
namespace Deck
variable (h : Deck X ε ξ s l' C K L R H E w t₂ a₁)
include h
theorem price_diag :
    R*(4*E*H*L*(X^ε)^2)*(10*C^2/(mark C K)/E) ≤ X^(2*s+l'-3400*ξ) := by
  have hp := h.xp
  have he := h.ep
  have hn := h.markPos
  have hc := h.fine.fix (c:=40) (by norm_num) (by norm_num)
  have ht := (((((hc.mul h.saving hp).mul h.lSize.high hp).mul
    ((h.pow ε).nat 2 hp) hp).mul (h.modSize.high.nat 2 hp) hp).div h.markSize.low hp)
  refine le_trans (le_of_eq ?_) (ht.weaken h.one ?_).le
  · field_simp
    ring
  push_cast
  linarith [h.gap,h.slack]

theorem price_live :
    32*E^2*L^2*(X^ppm)^2*X^(2*s-l'-380*ppm) ≤ X^(2*s+l'-3400*ξ) := by
  have hp := h.xp
  rw [h.lift]
  have hc := h.fix (c:=32) (by norm_num) (by norm_num)
  have ht := (((hc.mul ((h.pow (4000*ξ)).nat 2 hp) hp).mul (h.lSize.high.nat 2 hp) hp).mul
    ((h.pow ppm).nat 2 hp) hp).mul (h.pow (2*s-l'-380*ppm)) hp
  exact (ht.weaken h.one (by push_cast;linarith [h.tiny,ppm_pos])).le

theorem smallL : 2*L ≤ X^20 :=
  (h.top (h.c2.mul h.lSize.high h.xp) (by unfold ppm;linarith [h.toRegime.width])).trans
    (le_self_pow₀ h.one (by decide : (20:ℕ) ≠ 0))

theorem smallProd : 4*E*H*L ≤ X^20 := by
  have hf := ((h.c2.mul h.liftHigh h.xp).mul h.hSize h.xp).mul h.lSize.high h.xp
  rw [show (4:ℝ)*E = 2*(2*E) by ring]
  refine (h.top hf ?_).trans (le_self_pow₀ h.one (by decide : (20:ℕ) ≠ 0))
  have := h.tiny
  unfold ppm at *
  linarith [h.toRegime.width,h.pulse_small]

end Deck

end
end
end Collisions.Switch
