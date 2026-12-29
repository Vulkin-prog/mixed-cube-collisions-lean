module

public import MixedCube.RiBatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A uniform reciprocity remainder on the full product range -/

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
theorem n_low (hn : K*L < (n:ℝ)) : X^(49/100:ℝ) ≤ n :=
  h.toAmbient.low (h.product.low.trans hn.le) (by linarith [h.tinyE,h.start])

theorem q_low (he : e ∈ box E) (hq : q ∈ lanes (Q*E) e) : X^(49/100:ℝ) ≤ q :=
  h.toAmbient.low (h.half (h.modSize.low.trans (by linarith [(h.lane he hq).1])))
    (by linarith [h.tinyE,h.little])

theorem swap (hn : K*L < (n:ℝ)) (he : e ∈ box E) (hq : q ∈ lanes (Q*E) e)
    (hc : n.Coprime q) (hi : Row (span Q M) I) (ha : |(a₁:ℝ)| ≤ X^ξ) :
    ‖oscillation I a₁ n q - Switch.turn I a₁ n q‖ ≤ X^(-(75/100):ℝ) := by
  have hp := h.xp
  have hn' : 0 < n := by exact_mod_cast h.product.high.nn.trans_lt hn
  have hq' := lane_pos h.dp.le hq
  rw [oscillation,Switch.turn,← sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  have hw (i : ℕ) (hit : i ∈ I) : ‖spin n q (a₁*i) - spin q n (-(a₁*i))‖ ≤
      8*(X^ξ*X^pulse s)/((n:ℝ)*q) := by
    refine (Switch.swap_error hn' hq' hc (a₁*i)).trans ?_
    rw [Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast]
    have := h.span_high.le
    gcongr; exact (hi.high i hit).trans this
  refine (sum_le_sum hw).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc]
  have hh : Cover X (I.card:ℝ) (pulse s) := ⟨by positivity,(hi.card (by positivity)).trans h.span_high.le⟩
  have ht := hh.mul ((h.fix (c:=8) (by norm_num) (by norm_num)).mul
    ((h.pow ξ).mul (h.pow (pulse s)) hp) hp) hp
  have hl := mul_le_mul (h.n_low hn) (h.q_low he hq) (by positivity) (by positivity)
  rw [← Real.rpow_add hp] at hl
  exact ((ht.div hl hp).weaken h.one (by linarith [h.tinyE,h.little,h.pulse_small])).le

end Field

end
end
end Collisions.Rise
