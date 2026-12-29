module

public import MixedCube.RiReject
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Summing the loss on nonsquarefree parts of the common divisor -/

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

def loss (Z V : ℝ) (n : ℕ) := Z + if ¬Thin V n then V else 0

theorem loss_nn (hz : 0 ≤ Z) (hv : 0 ≤ V) (n : ℕ) : 0 ≤ loss Z V n :=
  add_nonneg hz (by split <;> positivity)

theorem loss_sum (hn : 0 ≤ N) (hz : 1 ≤ Z) (hv : 0 < V) :
    ∑ n ∈ box N, loss Z V n ≤ 6*N*Z := by
  simp only [loss,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  have h₁ := mul_le_mul_of_nonneg_right (FreeNumerator.card_box hn) (zero_le_one.trans hz)
  have h₂ := (le_div_iff₀ hv).mp (Progressions.large_squares hn hv)
  nlinarith

theorem large_lem (hd : 0 < D) (hh : D ≤ d) (hp : D ≤ P) :
    1+4*P/d ≤ 5*P/D := by
  have := hd.trans_le hp
  refine (add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hd hh)).trans ?_
  field_simp
  linarith

theorem count_lost (hp : V*D ≤ P) (hd : 0 < D) (hh : D ≤ d) (hv : 1 ≤ V)
    (ht : V < n) (hu : U = V*V^2) (hc : n.Coprime d) (hz : tau n ≤ Z) :
    ((discarded P U n d).card:ℝ) ≤ loss Z V n * (5*P/(V*D)) := by
  have hd' : 0 < d := by exact_mod_cast hd.trans_le hh
  have hv' := zero_lt_one.trans_le hv
  have h₀ : D ≤ P := (le_mul_of_one_le_left hd.le hv).trans hp
  have hn := (hd.trans_le h₀).le
  by_cases h : Thin V n
  · rw [loss,ite_eq_right (not_not.mpr h),add_zero]
    refine (thin_count hn hv' ht h hu hd' hc).trans (mul_le_mul hz ?_ (by positivity)
      ((show 0 ≤ tau n by unfold tau;positivity).trans hz))
    have hh' : 1+4*P/(V*d) ≤ 5*P/(V*D) := by
      refine (add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < V*D)
        (mul_le_mul_of_nonneg_left hh hv'.le))).trans ?_
      field_simp
      linarith
    exact hh'
  refine (class_count (n:=n) hn hd' (filter_subset _ _) (fun _ hm => (mem_filter.mp hm).2.1)).trans ?_
  rw [loss,ite_eq_left h]
  refine (large_lem hd hh h₀).trans (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      ((show 0 ≤ tau n by unfold tau;positivity).trans hz)) (by positivity : 0 ≤ 5*P/(V*D))))
  field_simp

end
end
end Collisions.Rise
