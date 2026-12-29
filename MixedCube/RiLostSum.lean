module

public import MixedCube.RiLost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Summing over the first product and the auxiliary prime -/

namespace Collisions.Rise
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
open Marked (invN invN_mul invN_coe spin spin_norm spin_crt spin_replace phase_motion)
open Progressions (Thin)
variable {σ₀ τ₀ a₀' η₀ : ℤ} {b₀' y₁ y₂ y₃ c₂ c₃ t₄ e₃ q₀ q₁ q₂ : ℕ}
variable {F₀ G₀ U₀ V₀ : ℕ → ℂ} {K₀ L₂ R₁ Y₁ N₂ : ℝ}
open Levels (ppm ppm_pos pulse Regime)
open Progressions (Near)
open Switch (Badge lanes mem_lanes lane_pos spin_ch)
variable {n₀' q₃ : ℕ} {u₄ : ℕ → ℂ}
variable {p₃ : Badge}
open Progressions (mult joined fibers fibers_card joined_le)
open Switch (partOf extracted_le retained)
namespace Field
variable (h : Field X ε ξ s l' M K L Q E)
include h
theorem lifts (he : E₀ ⊆ box E) : (E₀.card:ℝ) ≤ 2*E :=
  (Nat.cast_le.mpr (card_le_card he)).trans (FreeNumerator.card_box h.ep.le)

theorem lost_sum (hn : K*L ≤ N) (hn' : N ≤ 2*(K*L)) (he : E₀ ⊆ box E)
    (hi : Row H I) (ha : a₁ ≠ 0) (hh : |(a₁:ℝ)| ≤ X^ξ) :
    ∑ n ∈ box N, ∑ e ∈ E₀, ∑ q ∈ lanes (Q*E) e with n.Coprime (q*e),
      ((discarded (K*L) (X^(30*ξ)) n (q*e)).card:ℝ) * ‖oscillation I a₁ n q‖ ≤
    X^(2*s-9*ξ) := by
  have hp := h.xp
  have hq := h.qp
  have hk := h.kp
  have hl := h.lp
  have hv := h.ep
  have hn₀ := h.product.high.nn.trans hn
  have hab (n : ℕ) (h₁ : n ∈ box N) (e : ℕ) (h₂ : e ∈ E₀) :=
    h.per_entry (hn.trans_lt ((mem_box hn₀).mp h₁).1)
      ((Switch.boxed hn₀ h₁).2.trans (by linarith [h.productX])) (he h₂) hi ha hh
  refine (sum_le_sum fun n hi => sum_le_sum (hab n hi)).trans ?_
  simp only [sum_const,nsmul_eq_mul,← mul_sum,← sum_mul]
  have hl' := loss_sum hn₀ h.logs.one (Real.rpow_pos_of_pos hp (10*ξ))
  have hd := h.fix (c:=240) (by norm_num) (by norm_num)
  have hc := (((hd.mul (h.band hn hn').high hp).mul h.product.high hp).mul ((h.pow ε).nat 3 hp)
    hp).div (le_refl (X^(10*ξ))) hp
  refine le_trans ?_ (hc.weaken h.one (by push_cast;linarith [h.slack,h.pos])).le
  have hnn := sum_nonneg (s:=box N) fun n _ =>
    loss_nn (Real.rpow_pos_of_pos hp ε).le (Real.rpow_pos_of_pos hp (10*ξ)).le n
  refine le_trans (b:=2*E * (6*N*X^ε * (5*(K*L)/(X^(10*ξ)*(Q*E))) * (4*Q*X^ε*X^ε))) ?_ ?_
  · gcongr; exact h.lifts he
  exact le_of_eq (by field_simp;ring)

end Field

end
end
end Collisions.Rise
