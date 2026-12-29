module

public import MixedCube.RiLow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Summing the low-conductor terms with a single reciprocal phase -/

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

theorem low_mixed (hx : Ambient X ε) (hd : 0 < D) (he : 0 < e) (hw : 0 ≤ W)
    (hu : 4*D ≤ 2*X) (hs : ((lanes D e).card:ℝ) ≤ Q)
    (hn : 0 < n) (hm : 0 < m) (j : ℤ) :
    ‖∑ q ∈ lanes D e, low W (q*e) n m * spin q n j‖ ≤
      W^2 * (W * (((X^ε)^2 * X^ε) * (2*D⁻¹ * (tau m * baseCost n j Q)))) := by
  have hp := hx.xp
  have h₀ := base_nn hn ((Nat.cast_nonneg _).trans hs) j
  have ht : 0 ≤ tau m := by unfold tau;positivity
  have hh (q : ℕ) (hq : q ∈ lanes D e) :
      low W (q*e) n m * spin q n j =
        ∑ v ∈ tests W, coefficient v * rawTest (level v) n m * mixedTerm n m e v.1 j q := by
    rw [low_expand (Nat.mul_pos (lane_pos hd.le hq) he) hw,sum_mul]
    exact sum_congr rfl fun v _ => by unfold mixedTerm kernel;split <;> ring
  rw [sum_congr rfl hh,sum_comm]
  simp only [← mul_sum]
  refine (norm_sum_le ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (tests_card hw) (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun v hv => ?_
  have h₁ := ((FreeNumerator.mem_upto hw).mp ((test_mem hw).mp hv).1).1
  have h₂ : ‖rawTest (level v) n m‖ ≤ 1 := by unfold rawTest;split <;> simp
  rw [norm_mul,norm_mul]
  exact mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) h₂).trans (coeff_le hw hv))
    (mixed_sum hx hd hu hs hn hm h₁ j) (norm_nonneg _) hw

end
end
end Collisions.Rise
