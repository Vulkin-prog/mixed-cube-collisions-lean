module

public import MixedCube.RiBadCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Average cost of the excluded pairs before reciprocity -/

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
theorem scale_eq : X^(30*ξ) = X^(10*ξ)*(X^(10*ξ))^2 := by
  rw [← Real.rpow_mul_natCast h.xp.le,← Real.rpow_add h.xp]
  congr 1;push_cast;ring

theorem reserve : X^(10*ξ) * (Q*E) ≤ K*L := by
  have := h.dp
  have := h.xp
  nlinarith [h.many,mul_pos h.dp (Real.rpow_pos_of_pos h.xp (10*ξ))]

theorem threshold : X^(10*ξ) ≤ K*L :=
  (le_mul_of_one_le_right (Real.rpow_pos_of_pos h.xp _).le h.prim).trans h.reserve

theorem rejected (hn : K*L < (n:ℝ)) (hu : (n:ℝ) ≤ X)
    (hq : q ∈ lanes (Q*E) e) (hc : n.Coprime (q*e)) :
    ((discarded (K*L) (X^(30*ξ)) n (q*e)).card:ℝ) ≤
      loss (X^ε) (X^(10*ξ)) n * (5*(K*L)/(X^(10*ξ)*(Q*E))) :=
  count_lost h.reserve h.dp (by simpa using ((mem_lanes h.dp.le).mp hq).1.le)
    (Real.one_le_rpow h.one (by linarith [h.sp])) (h.threshold.trans_lt hn) h.scale_eq hc
    (h.tau_bound (hu.trans (le_self_pow₀ h.one (by decide : (20:ℕ) ≠ 0))))

theorem per_entry (hn : K*L < (n:ℝ)) (hu : (n:ℝ) ≤ X) (he : e ∈ box E) (hi : Row H I)
    (ha : a₁ ≠ 0) (hh : |(a₁:ℝ)| ≤ X^ξ) :
    ∑ q ∈ lanes (Q*E) e with n.Coprime (q*e),
      ((discarded (K*L) (X^(30*ξ)) n (q*e)).card:ℝ) * ‖oscillation I a₁ n q‖ ≤
    loss (X^ε) (X^(10*ξ)) n * (5*(K*L)/(X^(10*ξ)*(Q*E))) * (4*Q*X^ε*X^ε) := by
  have := h.xp
  have := h.dp
  have := h.kp
  have := h.lp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.avg hn hu he hi ha hh)
    (mul_nonneg (loss_nn (by positivity) (by positivity) _) (by positivity)))
  rw [mul_sum]
  exact sum_le_sum fun q hq => mul_le_mul_of_nonneg_right
    (h.rejected hn hu (mem_filter.mp hq).1 (mem_filter.mp hq).2) (norm_nonneg _)

end Field

end
end
end Collisions.Rise
