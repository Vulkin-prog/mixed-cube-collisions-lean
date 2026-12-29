module

public import MixedCube.RiLow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A power saving in the mixed sum without averaging the common divisor -/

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
theorem low_d : 4*(Q*E) ≤ X :=
  h.top ((h.fix (c:=4) (by norm_num) (by norm_num)).mul h.full.high h.xp)
    (by linarith [h.tinyE,h.sp,h.stop])

theorem nbound (hu : (n:ℝ) ≤ 4*(K*L)) : Cover X (n:ℝ) (601/1000) :=
  ⟨by positivity,hu.trans (((h.fix (c:=4) (by norm_num) (by norm_num)).mul h.product.high h.xp).weaken
    h.one (by linarith [h.tinyE,h.stop])).le⟩

theorem divisor (hu : (n:ℝ) ≤ 4*(K*L)) : Cover X (tau n) ε :=
  ⟨by unfold tau;positivity,h.tau_bound ((hu.trans h.productX).trans
    (le_self_pow₀ h.one (by decide : (20:ℕ) ≠ 0)))⟩

theorem fixed_h (ha : |(a₁:ℝ)| ≤ X^ξ) (hi : (i:ℝ) ≤ span Q M) :
    Cover X ((-(a₁*i)).natAbs:ℝ) (102/1000) := by
  rw [← Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,Int.cast_abs,Int.cast_neg,
    abs_neg,Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast]
  have hc : Cover X |(a₁:ℝ)| ξ := ⟨abs_nonneg _,ha⟩
  have hh : Cover X (i:ℝ) (pulse s) := ⟨by positivity,hi.trans h.span_high.le⟩
  exact (hc.mul hh h.xp).weaken h.one (by linarith [h.little,h.pulse_small])

theorem base_price (hn : K*L < (n:ℝ)) (hu : (n:ℝ) ≤ 4*(K*L)) (hj : a₂ ≠ 0)
    (ha : Cover X (a₂.natAbs:ℝ) (102/1000)) :
    Cover X (baseCost n a₂ (4*Q)) (36/100) := by
  have hp := h.xp
  have hn' := h.product.high.nn.trans_lt hn
  have hd : Cover X (ng n a₂:ℝ) (102/1000) := ⟨by positivity,(Nat.cast_le.mpr
    (Nat.gcd_le_right n (Int.natAbs_pos.mpr hj))).trans ha.le⟩
  have h₁ := (h.divisor hu).mul (h.budget.root (h.nbound hu)) hp
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 0 < n by exact_mod_cast hn')
  have hlog : Cover X (1+Real.log n) ε :=
    ⟨add_nonneg zero_le_one (Real.log_nonneg hn₁),(add_le_add le_rfl
      (Real.log_le_log hn' (by linarith [h.productX]))).trans h.logs.l⟩
  have hh : Cover X (4*Q/(n:ℝ)) ε := by
    have := h.qp
    refine ⟨by positivity,le_trans ?_ (h.fix (c:=4) (by norm_num) (by norm_num)).le⟩
    rw [div_le_iff₀ hn'];linarith [h.qN]
  exact (((h₁.mul (h.budget.root hd) hp).mul (h.pair hlog hh) hp).weaken h.one
    (by rw [max_self];linarith [h.tinyE]))

end Field

end
end
end Collisions.Rise
