module

public import MixedCube.RiBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The first weighted dispersion square at its original lengths -/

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
variable {A₅ B₅ C₅ : ℕ → ℕ → ℂ} {π₁ π₂ : ℕ → ℕ → ℕ → ℂ}
open PrimeVariance (DC)
open Progressions (Test point point_read readChar onSet onSet_apply sum_high error)
open FreeNumerator.Conduct (twistI chare chare_nn pool mem_pool)
variable {χ ψ : DC d} {Ω : Finset (DC d)}
open Switch (lamp lamp_nn lamp_near triangle triangle_norm init_row)
namespace Field
variable (h : Field X ε ξ s l' M K L Q E)
include h
theorem lit_bound (he : E₀ ⊆ box E) (ha : a₁ ≠ 0) (hh : |(a₁:ℝ)| ≤ X^ξ)
    (hg : ∀ k ∈ box K, ‖G₀ k‖ ≤ X^ε) (hv : ∀ l ∈ box L, ‖V₀ l‖ ≤ 1) :
    let R := remainder (K*L) (X^ξ) (join K L G₀ V₀)
    (span Q M:ℝ) * lit (Q*E) E₀ a₁ R (span Q M) ≤ X^(2*s-9*ξ/10) := by
  let R := remainder (K*L) (X^ξ) (join K L G₀ V₀)
  let f := profile (Q*E) E₀ a₁ R
  let H := span Q M
  have hp : 0 < (H:ℝ) := by exact_mod_cast h.span_pos
  have hz : ‖f 0‖ ≤ X^(2*s-97*ξ/100) := by
    rw [show f = profile (Q*E) E₀ a₁ R from rfl,profile_zero]
    exact h.zero he (α:=join K L G₀ V₀)
      fun n hn => h.normal hg hv n (wide_sub h.product.high.nn hn)
  have ht : ‖triangle H f‖ ≤ H*(X^(2*s-97*ξ/100)+X^(2*s-6*ξ)+X^(2*s-6*ξ)) := by
    apply triangle_norm _ hz
    · intro i hi
      rw [show f = profile (Q*E) E₀ a₁ R from rfl,profile_sum]
      exact h.off he (init_row le_rfl hi) ha hh hg hv
    intro i hi
    simp only [f,profile_flip,profile_sum]
    exact h.off he (init_row le_rfl hi) (neg_ne_zero.mpr ha)
      (by rw [Int.cast_neg,abs_neg];exact hh) hg hv
  have hc := h.pow (2*s-97*ξ/100)
  have hd := h.pow (2*s-6*ξ)
  have hu := ((h.pair (h.pair hc hd) hd).weaken h.one ((by
    rw [max_eq_left (by linarith [h.sp] : 2*s-6*ξ ≤ 2*s-97*ξ/100),
      max_eq_left (by linarith [h.pos,h.sp])]
    linarith [h.slack,h.pos]) : _ ≤ 2*s-9*ξ/10)).le
  change (H:ℝ) * lit (Q*E) E₀ a₁ R H ≤ _
  rw [← Real.norm_of_nonneg (lit_nn ..),← Complex.norm_real,lit_eq h.dp.le,norm_div,norm_pow,
    Complex.norm_natCast,← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left hu hp.le)) hp.le).trans_eq
    (by ring)

end Field

end
end
end Collisions.Rise
