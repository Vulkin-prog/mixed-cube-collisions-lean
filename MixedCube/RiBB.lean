module

public import MixedCube.RiBBScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Both factors projected to low conductors -/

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
theorem low_pair (n m : ℕ) (hq : q ∈ lanes (Q*E) e) (he : e ∈ box E) (ha : a₁ ≠ 0)
    (hh : |(a₁:ℝ)| ≤ X^ξ) (hi : 0 < i) (hu : (i:ℝ) ≤ span Q M) :
    ‖∑ b ∈ units (q*e), low (X^ξ) (q*e) b n * low (X^ξ) (q*e) b m * spin b q (a₁*i)‖ ≤
      X^(-(639/1000):ℝ) := by
  have hp := h.xp
  have hq' := lane_pos h.dp.le hq
  have he' := (Switch.boxed h.ep.le he).1
  have hd := Nat.mul_pos hq' he'
  have hc := h.minor_coeff hq he ha hh hi hu
  have ht := h.inv_phi (h.du hq).1 (h.du hq).2
  have hw : 0 ≤ X^ξ := by positivity
  have hv := (spin_fourier hq' he' (a₁*i)).damp hc.nn hd hw m
  have hy := ((h.pow ξ).nat 2 hp)
  have hz := hy.mul ((h.pow ξ).mul (ht.mul hc hp) hp) hp
  have h₀ := hy.mul ((h.pow ξ).mul (ht.mul hz hp) hp) hp
  simp only [mul_assoc]
  exact ((hv.damp hz.nn hd hw n).plain).trans (h₀.weaken h.one
    (by push_cast;linarith [h.little,h.tinyE])).le

theorem projected_pair (n m : ℕ) (he : e ∈ box E) (ha : a₁ ≠ 0)
    (hh : |(a₁:ℝ)| ≤ X^ξ) (hi : Row (span Q M) I) :
    ‖∑ q ∈ lanes (Q*E) e, ∑ b ∈ units (q*e),
      low (X^ξ) (q*e) b n * low (X^ξ) (q*e) b m * oscillation I a₁ b q‖ ≤
      X^(-(36/1000):ℝ) := by
  have hp := h.xp
  have h₀ : Cover X (I.card:ℝ) (pulse s) := ⟨by positivity,(hi.card (by positivity)).trans h.span_high.le⟩
  have h₁ := (h.fix (c:=4) (by norm_num) (by norm_num)).mul h.modSize.high hp
  have h₂ := h₁.mul (h₀.mul (h.pow (-(639/1000))) hp) hp
  refine (norm_sum_le ..).trans (le_trans ?_ (h₂.weaken h.one
    (by linarith [h.pulse_small,h.tinyE])).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.lane_card he) (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun q hq => ?_
  simp only [oscillation,mul_sum]
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  exact (norm_sum_le ..).trans (sum_le_sum fun i hi' =>
    h.low_pair n m hq he ha hh (hi.pos i hi') (hi.high i hi'))

end Field

end
end
end Collisions.Rise
