module

public import MixedCube.SwSpread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The switched estimate with a moving interval on the short factor -/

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
variable {J₄ : ℕ → ℕ → ℕ → Finset ℕ}
namespace Deck
variable (h : Deck X ε ξ s l' C K L R H E w t₂ a₁)
include h
open PrimeVariance.Sift (modulus)

theorem moving (hi : Row H I) (hs : ∀ r ∈ upto R, ∀ p ∈ S₄ r, Allowed E L b r p)
    (ha : ∀ r ∈ upto R, ∀ p ∈ S₄ r, ‖A₄ r p‖ ≤ 1)
    (hj : ∀ r ∈ upto R, ∀ z ∈ sheet C K w r, Row X (J₄ r z.1 z.2)) (o t : ℤ) :
    ∑ r ∈ upto R, ∑ z ∈ sheet C K w r,
      ‖clipped I (J₄ r z.1 z.2) (S₄ r) (A₄ r) b w r o a₁ t z.1 z.2‖ ≤
      X^(2*s-1490*ξ) := by
  have hp := h.xp
  have hh (r : ℕ) (hr : r ∈ upto R) (p : ℕ × ℕ) (hh : p ∈ S₄ r) :
      0 < p.2 ∧ (p.2:ℝ) ≤ X := by
    obtain ⟨hl,hu⟩ := boxed h.lp.le (mem_product.mp (hs _ hr p hh).1).2
    exact ⟨hl,hu.trans (h.top (h.c2.mul h.lSize.high hp)
      (by unfold ppm;linarith [h.toRegime.width]))⟩
  have hu := Projection.cut_cost (by linarith [h.large] : 4 ≤ X) h.fine.logs
  refine (sum_le_sum fun r hr => sum_le_sum fun z hz => spread_le h.one (hh r hr)
    (hj r hr z hz) I (A₄ r) b w r o a₁ t z.1 z.2).trans ?_
  have he := ((h.pow ε).nat 2 hp).mul (h.pow (2*s-1500*ξ)) hp
  refine le_trans ?_ (he.weaken h.one (by push_cast;linarith [h.gap,h.slack])).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (by positivity))
  conv_lhs =>
    enter [2,r]
    rw [sum_comm]
  rw [sum_comm,sum_mul]
  refine sum_le_sum fun u _ => ?_
  simp only [← mul_sum]
  refine mul_le_mul_of_nonneg_left (h.first_power hi hs ?_ o t) (by
    exact mul_nonneg (by norm_num) (FreeNumerator.Cut.weight_pos u).le)
  exact fun r hr p hh' => (spread_norm ..).trans_le (ha r hr p hh')

end Deck

end
end
end Collisions.Switch
