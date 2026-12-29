module

public import MixedCube.RiLostSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Splitting the full progression into retained and excluded terms -/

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

def progression (P : ℝ) (n d : ℕ) := (upto (4*P)).filter fun m => n ≡ m [MOD d]

def kept (P U : ℝ) (n d : ℕ) :=
  (upto (4*P)).filter fun m => n ≡ m [MOD d] ∧ survives U n m

def batch (N D : ℝ) (E₀ : Finset ℕ) (F G : ℕ → ℂ) (P : ℕ → ℕ → Finset ℕ)
    (u : ℕ → ℕ → ℂ) :=
  ∑ n ∈ box N, ∑ e ∈ E₀, ∑ q ∈ lanes D e with n.Coprime (q*e),
    F n * (∑ m ∈ P n (q*e), G m) * u n q

theorem batch_split (N P D U : ℝ) (E₀ : Finset ℕ) (F G : ℕ → ℂ) (u : ℕ → ℕ → ℂ) :
    batch N D E₀ F G (progression P) u =
      batch N D E₀ F G (kept P U) u + batch N D E₀ F G (discarded P U) u := by
  have he (n d : ℕ) :
      ∑ m ∈ progression P n d, G m = (∑ m ∈ kept P U n d, G m) + ∑ m ∈ discarded P U n d, G m := by
    simpa only [progression,filter_filter,kept,discarded] using
      (sum_filter_add_sum_filter_not (progression P n d) (survives U n) G).symm
  simp only [batch,he,mul_add,add_mul,sum_add_distrib]

theorem batch_sub (N D : ℝ) (E₀ : Finset ℕ) (F G : ℕ → ℂ)
    (P : ℕ → ℕ → Finset ℕ) (u v : ℕ → ℕ → ℂ) :
    batch N D E₀ F G P u - batch N D E₀ F G P v =
      batch N D E₀ F G P (fun n q => u n q-v n q) := by
  simp only [batch,mul_sub,sum_sub_distrib]

theorem batch_price (hf : ∀ n ∈ box N, ‖F₀ n‖ ≤ Z) (hg : ∀ m ∈ upto (4*P), ‖G₀ m‖ ≤ Z)
    (hh : ∀ n d, P₁ n d ⊆ upto (4*P)) (hz : 0 ≤ Z) (D : ℝ) (E₀ : Finset ℕ) (u : ℕ → ℕ → ℂ) :
    ‖batch N D E₀ F₀ G₀ P₁ u‖ ≤
      Z^2 * ∑ n ∈ box N, ∑ e ∈ E₀, ∑ q ∈ lanes D e with n.Coprime (q*e),
        ((P₁ n (q*e)).card:ℝ) * ‖u n q‖ := by
  simp only [batch,mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun n hn => (norm_sum_le ..).trans
    (sum_le_sum fun e _ => (norm_sum_le ..).trans (sum_le_sum fun q _ => ?_)))
  rw [norm_mul,← mul_sum,norm_mul]
  have hl := (norm_sum_le (P₁ n (q*e)) G₀).trans (sum_le_sum fun m hm => hg m (hh _ _ hm))
  rw [sum_const,nsmul_eq_mul] at hl
  exact (mul_le_mul_of_nonneg_right (mul_le_mul (hf _ hn) hl (norm_nonneg _) hz)
    (norm_nonneg _)).trans_eq (by ring)

end
end
end Collisions.Rise
