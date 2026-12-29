module

public import MixedCube.RiWeilCost
public import MixedCube.RiMixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A uniform bound for the reciprocal part of the mixed product -/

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
open FreeNumerator (recPhase recPhase_std ng AP)
open FreeNumerator.Kl (coeff coeff_nonneg)
open Progressions (rawTest)
open FreeNumerator.Conduct (chiDelta)
variable {v₁ v₂ v₃ : ℕ × ℕ}
namespace Field
variable (h : Field X ε ξ s l' M K L Q E)
include h
theorem low_mixed_rate (hn : K*L < (n:ℝ)) (hu : (n:ℝ) ≤ 4*(K*L)) (hm : 0 < m)
    (hv : (m:ℝ) ≤ 4*(K*L)) (he : e ∈ box E) (ha : a₁ ≠ 0) (hh : |(a₁:ℝ)| ≤ X^ξ)
    (hi : Row (span Q M) I) (hit : i ∈ I) :
    ‖∑ q ∈ lanes (Q*E) e, low (X^ξ) (q*e) n m * spin q n (-(a₁*i))‖ ≤
      X^(-(13/100):ℝ) := by
  have hp := h.xp
  have hn' : 0 < n := by exact_mod_cast h.product.high.nn.trans_lt hn
  have h₀ := hi.pos _ hit
  have hz : -(a₁*(i:ℤ)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero ha (by positivity))
  have hl := low_mixed h.toAmbient h.dp (Switch.boxed h.ep.le he).1
    (by positivity : 0 ≤ X^ξ) (by linarith [h.low_d]) (h.lane_card he) hn' hm (-(a₁*i))
  have h₁ := (h.divisor hv).mul (h.base_price hn hu hz (h.fixed_h hh (hi.high i hit))) hp
  have h₂ := (h.c2.div h.full.low hp).mul h₁ hp
  have h₃ := (((h.pow ε).nat 2 hp).mul (h.pow ε) hp).mul h₂ hp
  have h₄ := ((h.pow ξ).nat 2 hp).mul ((h.pow ξ).mul h₃ hp) hp
  rw [← div_eq_mul_inv (2:ℝ)] at hl
  exact hl.trans (h₄.weaken h.one (by push_cast;linarith [h.little,h.tinyE])).le

theorem low_turn (hn : K*L < (n:ℝ)) (hu : (n:ℝ) ≤ 4*(K*L)) (hm : 0 < m)
    (hv : (m:ℝ) ≤ 4*(K*L)) (he : e ∈ box E) (ha : a₁ ≠ 0) (hh : |(a₁:ℝ)| ≤ X^ξ)
    (hi : Row (span Q M) I) :
    ‖∑ q ∈ lanes (Q*E) e, low (X^ξ) (q*e) n m * Switch.turn I a₁ n q‖ ≤
      X^(-(28/1000):ℝ) := by
  have hp := h.xp
  simp only [Switch.turn,mul_sum]
  rw [sum_comm]
  refine (norm_sum_le ..).trans ((sum_le_sum
    (fun _ hit => h.low_mixed_rate hn hu hm hv he ha hh hi hit)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hc : Cover X (I.card:ℝ) (pulse s) := ⟨by positivity,(hi.card (by positivity)).trans h.span_high.le⟩
  exact ((hc.mul (h.pow _) hp).weaken h.one (by linarith [h.pulse_small])).le

end Field

end
end
end Collisions.Rise
