module

public import MixedCube.RiSwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The reciprocity error after summation over all pairs -/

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
theorem swap_total (hn : K*L ≤ N) (hn' : N ≤ 2*(K*L)) (he : E₀ ⊆ box E)
    (hi : Row (span Q M) I) (ha : |(a₁:ℝ)| ≤ X^ξ)
    (hf : ∀ n ∈ box N, ‖F₀ n‖ ≤ (X^ε)^3) (hg : ∀ m ∈ upto (4*(K*L)), ‖G₀ m‖ ≤ (X^ε)^3)
    (U : ℝ) :
    ‖batch N (Q*E) E₀ F₀ G₀ (kept (K*L) U) (oscillation I a₁) -
      batch N (Q*E) E₀ F₀ G₀ (kept (K*L) U) (Switch.turn I a₁)‖ ≤ X^(2*s-1/5) := by
  have hp := h.xp
  have hq := h.qp
  have hl := h.lp
  have hk := h.kp
  have hv := h.ep
  have hn₀ := h.product.high.nn.trans hn
  let Z := X^(-(75/100):ℝ)
  have hz : 0 ≤ Z := by unfold Z;positivity
  rw [batch_sub]
  refine (batch_price hf hg (fun _ _ => filter_subset ..) (by positivity) _ _ _).trans ?_
  have h₀ (n : ℕ) (hnn : n ∈ box N) (e : ℕ) (hee : e ∈ E₀) :
      ∑ q ∈ lanes (Q*E) e with n.Coprime (q*e),
        ((kept (K*L) U n (q*e)).card:ℝ) * ‖oscillation I a₁ n q - Switch.turn I a₁ n q‖ ≤
      4*Q * (4*(K*L)*Z) := by
    refine le_trans (b:=∑ _q ∈ lanes (Q*E) e with n.Coprime (_q*e), 4*(K*L)*Z)
      (sum_le_sum fun q hq' => ?_) ?_
    · have h₁ := (mem_filter.mp hq').1
      have h₂ := (Nat.coprime_mul_iff_right.mp (mem_filter.mp hq').2).1
      exact mul_le_mul ((Nat.cast_le.mpr <| card_le_card (filter_subset _ _)).trans
        (Progressions.upto_card (by positivity))) (h.swap (hn.trans_lt ((mem_box hn₀).mp hnn).1)
          (he hee) h₁ h₂ hi ha) (norm_nonneg _) (by positivity)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_filter_le ..)).trans
      (h.lane_card (he hee))) (by positivity)
  have h₁ := h.fix (c:=4) (by norm_num) (by norm_num)
  have h₂ := (h₁.mul h.modSize.high hp).mul ((h₁.mul h.product.high hp).mul
    (h.pow (-(75/100))) hp) hp
  have h₃ := (h.c2.mul (h.band hn hn').high hp).mul ((h.c2.mul
    (show Cover X E (4000*ξ) by rw [h.aux];exact h.pow _) hp).mul h₂ hp) hp
  have h₄ := (((h.pow ε).nat 3 hp).nat 2 hp).mul h₃ hp
  refine le_trans ?_ (h₄.weaken h.one (by push_cast;linarith [h.tinyE,h.little])).le
  refine mul_le_mul_of_nonneg_left ((sum_le_sum fun n hi => sum_le_sum (h₀ n hi)).trans ?_) (by positivity)
  simp only [sum_const,nsmul_eq_mul]
  gcongr
  · exact FreeNumerator.card_box hn₀
  exact h.lifts he

end Field

end
end
end Collisions.Rise
