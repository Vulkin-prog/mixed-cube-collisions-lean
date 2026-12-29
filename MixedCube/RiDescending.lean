module

public import MixedCube.RiResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Summation by parts with a decreasing reciprocal weight -/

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

theorem decreasing (hi : Row H I) (hn : 0 ≤ B) (ha : 0 ≤ A)
    (w : ℕ → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i ∧ w i ≤ A)
    (hd : ∀ i ∈ I, i+1 ∈ I → w (i+1) ≤ w i)
    (g : ℕ → ℂ) (hh : ‖∑ i ∈ I, g i‖ ≤ B)
    (hu : ∀ j, ‖∑ i ∈ I with j < i, g i‖ ≤ B) :
    ‖∑ i ∈ I, (w i:ℂ)*g i‖ ≤ 2*A*B := by
  rcases I.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty,norm_zero];positivity
  let m := I.min' h
  let n := I.max' h
  have hm := I.min'_mem h
  have hk := I.max'_mem h
  have he (i) (hi : i ∈ I) : m ≤ i ∧ i ≤ n := ⟨I.min'_le i hi,I.le_max' i hi⟩
  have hmn : m ≤ n := (he n hk).1
  rw [Levels.row_parts he (fun i => (w i:ℂ)) g]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw m hm).1]
  refine le_trans (add_le_add (mul_le_mul (hw m hm).2 hh (norm_nonneg _) ha)
    (norm_sum_le ..)) ?_
  have hi' (j : ℕ) (hj : j ∈ Ico m n) : w (j+1) ≤ w j := by
    obtain ⟨hl,hr⟩ := mem_Ico.mp hj
    exact hd j (hi.convex _ hm _ hk _ hl hr.le) (hi.convex _ hm _ hk _ (by omega) hr)
  refine le_trans (b:=A*B+∑ j ∈ Ico m n, (w j-w (j+1))*B)
    (add_le_add le_rfl (sum_le_sum fun j hj => ?_)) ?_
  · rw [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (hi' j hj))]
    exact mul_le_mul_of_nonneg_left (hu j) (sub_nonneg.mpr (hi' j hj))
  have hw' : ∑ j ∈ Ico m n, (w j-w (j+1)) = w m-w n := by
    simpa only [neg_sub_neg] using sum_Ico_sub (fun j => -w j) hmn
  rw [← sum_mul,hw']
  nlinarith [(hw m hm).2,(hw n hk).1]

end
end
end Collisions.Rise
