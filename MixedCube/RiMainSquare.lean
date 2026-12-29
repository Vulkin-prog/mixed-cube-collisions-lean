module

public import MixedCube.RiReopen
public import MixedCube.RiSwapTotal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The full unprojected contribution on an interval of nonzero frequencies -/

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
variable {P₁ P₂ : ℕ → ℕ → Finset ℕ} {u₅ v₅ : ℕ → ℕ → ℂ}
namespace Field
variable (h : Field X ε ξ s l' M K L Q E)
include h
theorem normal (hg : ∀ k ∈ box K, ‖G₀ k‖ ≤ X^ε) (hv : ∀ l ∈ box L, ‖V₀ l‖ ≤ 1) :
    ∀ n ∈ upto (4*(K*L)), ‖join K L G₀ V₀ n‖ ≤ (X^ε)^3 := by
  intro n hn
  have hp := h.xp
  obtain ⟨hl,hu⟩ := (FreeNumerator.mem_upto (mul_nonneg (by norm_num) h.product.high.nn)).mp hn
  have ht := h.tau_bound ((hu.trans h.productX).trans (le_self_pow₀ h.one (by decide : (20:ℕ) ≠ 0)))
  refine (joined_le hl (by positivity) zero_le_one hg hv).trans ?_
  rw [mul_one]
  exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans (by
    rw [← sq];exact pow_le_pow_right₀ h.logs.one (by decide))

theorem main_square (hn : K*L ≤ N) (hn' : N ≤ 2*(K*L)) (he : E₀ ⊆ box E)
    (hi : Row (span Q M) I) (ha : a₁ ≠ 0) (hh : |(a₁:ℝ)| ≤ X^ξ)
    (hf : ∀ n ∈ box N, ‖F₀ n‖ ≤ (X^ε)^3) (hg : ∀ k ∈ box K, ‖G₀ k‖ ≤ X^ε)
    (hv : ∀ l ∈ box L, ‖V₀ l‖ ≤ 1) :
    ‖batch N (Q*E) E₀ F₀ (join K L G₀ V₀) (progression (K*L)) (oscillation I a₁)‖ ≤
      X^(2*s-8*ξ) := by
  have hp := h.xp
  have hw := h.normal hg hv
  let U := X^(30*ξ)
  have hc := h.swap_total hn hn' he hi hh hf hw U
  have hu := h.retained hn hn' he ha hh hi hf hg hv
  rw [← batch_kept h.kp.le h.lp.le] at hu
  have h₁ := h.pair (h.pow (2*s-1/5)) (h.pow (2*s-1300*ξ))
  have h₂ := (((h.pow ε).nat 3 hp).nat 2 hp).mul (h.pow (2*s-9*ξ)) hp
  have hl := batch_price (P₁:=discarded (K*L) U) hf hw
    (fun _ _ => filter_subset ..) (by positivity) (Q*E) E₀ (oscillation I a₁)
  have hl' := hl.trans (mul_le_mul_of_nonneg_left (h.lost_sum hn hn' he hi ha hh)
    (sq_nonneg ((X^ε)^3)))
  have ht := norm_le_norm_sub_add (batch N (Q*E) E₀ F₀ (join K L G₀ V₀)
    (kept (K*L) U) (oscillation I a₁)) (batch N (Q*E) E₀ F₀ (join K L G₀ V₀)
    (kept (K*L) U) (Switch.turn I a₁))
  have hj := ht.trans (add_le_add hc hu)
  rw [batch_split N _ _ U]
  refine (norm_add_le ..).trans ((add_le_add hj hl').trans ?_)
  exact ((h.pair h₁ h₂).weaken h.one (by
    push_cast
    rw [← le_sub_iff_add_le,max_le_iff,← le_sub_iff_add_le,max_le_iff]
    exact ⟨⟨by linarith [h.slack,h.little,h.pos],by linarith [h.slack,h.pos]⟩,
      by linarith [h.slack,h.pos]⟩)).le

end Field

end
end
end Collisions.Rise
