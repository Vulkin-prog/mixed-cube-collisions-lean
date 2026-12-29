module

public import MixedCube.RiCross
public import MixedCube.RiLowNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The full mixed product per pair of original indices -/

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
theorem low_swap (hn : K*L < (n:ℝ)) (m : ℕ)
    (he : e ∈ box E) (hh : |(a₁:ℝ)| ≤ X^ξ) (hi : Row (span Q M) I) :
    ‖∑ q ∈ lanes (Q*E) e, low (X^ξ) (q*e) n m *
      (oscillation I a₁ n q - Switch.turn I a₁ n q)‖ ≤ X^(-(1/5):ℝ) := by
  have hp := h.xp
  have h₀ (q : ℕ) (hq : q ∈ lanes (Q*E) e) :
      ‖low (X^ξ) (q*e) n m * (oscillation I a₁ n q - Switch.turn I a₁ n q)‖ ≤
        ((X^ξ)^2*X^ξ)*X^(-(75/100):ℝ) := by
    by_cases hc : n.Coprime (q*e)
    · rw [norm_mul]
      have hd := Nat.mul_pos (lane_pos h.dp.le hq) (Switch.boxed h.ep.le he).1
      exact mul_le_mul (low_size hd (by positivity) _ _) (h.swap hn he hq
        (Nat.coprime_mul_iff_right.mp hc).1 hi hh) (norm_nonneg _) (by positivity)
    rw [low,ite_eq_right hc,zero_mul,norm_zero];positivity
  refine (norm_sum_le ..).trans ((sum_le_sum h₀).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have ht := (h.fix (c:=4) (by norm_num) (by norm_num)).mul h.modSize.high hp
  have hy := (((h.pow ξ).nat 2 hp).mul (h.pow ξ) hp).mul (h.pow (-(75/100))) hp
  exact (mul_le_mul_of_nonneg_right (h.lane_card he) (by positivity)).trans
    ((ht.mul hy hp).weaken h.one (by push_cast;linarith [h.little,h.tinyE])).le

theorem crossed (hn : K*L < (n:ℝ)) (hu : (n:ℝ) ≤ 4*(K*L)) (hm : 0 < m)
    (hv : (m:ℝ) ≤ 4*(K*L)) (he : e ∈ box E) (ha : a₁ ≠ 0) (hh : |(a₁:ℝ)| ≤ X^ξ)
    (hi : Row (span Q M) I) :
    ‖∑ q ∈ lanes (Q*E) e, low (X^ξ) (q*e) n m * oscillation I a₁ n q‖ ≤
      X^(-(27/1000):ℝ) := by
  have h₁ := h.low_swap hn m he hh hi
  simp only [mul_sub,sum_sub_distrib] at h₁
  have h₂ := h.low_turn hn hu hm hv he ha hh hi
  have h₃ := h.pair (h.pow (-(1/5))) (h.pow (-(28/1000)))
  refine le_trans (norm_le_norm_sub_add _ (∑ q ∈ lanes (Q*E) e, low (X^ξ) (q*e) n m *
      Switch.turn I a₁ n q)) ((add_le_add h₁ h₂).trans ?_)
  exact (h₃.weaken h.one (by rw [max_eq_right (by norm_num)];linarith [h.tinyE])).le

end Field

end
end
end Collisions.Rise
