module

public import MixedCube.RiWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Spectral expansion of the unweighted square -/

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

def column (P : ℝ) (α : ℕ → ℂ) (test : ℕ → ℕ → ℕ → ℂ) (d b : ℕ) :=
  ∑ n ∈ wide P, α n * test d b n

def inner (D : ℝ) (E₀ I : Finset ℕ) (a : ℤ) (A B : ℕ → ℕ → ℂ) :=
  ∑ e ∈ E₀, ∑ q ∈ lanes D e, ∑ b ∈ units (q*e),
     A (q*e) b * conj (B (q*e) b) * oscillation I a b q

theorem inner_flip (D : ℝ) (E₀ I : Finset ℕ) (a : ℤ) (A B : ℕ → ℕ → ℂ) :
    inner D E₀ I a B A = conj (inner D E₀ I (-a) A B) := by
  simp only [inner,osc_neg,map_sum,map_mul,starRingEnd_self_apply,mul_comm (B _ _)]

theorem inner_open (D : ℝ) (E₀ I : Finset ℕ) (a : ℤ) (A B : ℕ → ℕ → ℂ) :
    inner D E₀ I a (A-B) (A-B) =
      (inner D E₀ I a A A - inner D E₀ I a A B) -
      (inner D E₀ I a B A - inner D E₀ I a B B) := by
  simp only [inner,Pi.sub_apply,map_sub,sub_mul,mul_sub,sum_sub_distrib]
  ring

theorem column_conj (hd : 0 < d) (W P : ℝ) (α : ℕ → ℂ) (b : ℕ) :
    conj (column P α (low W) d b) =
    ∑ n ∈ wide P, conj (α n) * low W d b n := by
  simp only [column,map_sum,map_mul,low_char hd]

theorem column_dep (P : ℝ) (α : ℕ → ℂ)
    (h : ∀ m, Depends (fun d b => π₁ d b m)) : Depends (column P α π₁) := by
  intro d a b ha
  exact sum_congr rfl fun m _ => congrArg (α m * ·) (h m ha)

theorem shift_lane {R : Type*} [AddCommMonoid R] (D : ℝ) (E₀ J : Finset ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → R) :
    ∑ e ∈ E₀, ∑ q ∈ lanes D e, ∑ b ∈ units (q*e), ∑ n ∈ J, f e q b n =
      ∑ n ∈ J, ∑ e ∈ E₀, ∑ q ∈ lanes D e, ∑ b ∈ units (q*e), f e q b n := by
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_comm

end
end
end Collisions.Rise
