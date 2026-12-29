module

public import MixedCube.SwSheet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Removing both positive majorants on the original ranges -/

namespace Collisions.Switch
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
namespace Deck
variable (h : Deck X ε ξ s l' C K L R H E w t₂ a₁)
include h
theorem shadow (hd : 0 < d) (r : ℕ) (f : ℕ → ℕ → ℂ) :
    ∑ z ∈ sheet C K w r, ‖f z.1 z.2‖^2 ≤
    8 * square C w r d (mark C K) f := by
  let G (c k : ℕ) := lamp (c*d) (mark C K*d) k * ‖f c k‖^2
  have hn (c k : ℕ) : 0 ≤ G c k := mul_nonneg (lamp_nn ..) (sq_nonneg _)
  have he (c : ℕ) : 0 ≤ weight (c/C) * ∑ k ∈ range (c*d), G c k :=
    mul_nonneg (weight_nn _) (sum_nonneg fun k _ => hn c k)
  rw [sheet,sum_product,square,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (into_arena h.cp)
    (fun c _ _ => mul_nonneg (by norm_num) (he c)))
  refine sum_le_sum fun c hc => ?_
  have hi := (mem_filter.mp hc).1
  have hh : box K ⊆ range (c*d) := fun k hk => (h.lit hi hk hd).1
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hh
    (fun k _ _ => hn c k)) (mul_nonneg (by norm_num) (weight_nn _)))
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [← mul_assoc]
  apply le_mul_of_one_le_left (sq_nonneg _)
  exact (by norm_num : (1:ℝ) ≤ 8*(1/2)*(1/4)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (weight_lower h.cp hi) (by norm_num))
    (h.lit hi hk hd).2 (by norm_num) (mul_nonneg (by norm_num) (weight_nn _)))

theorem plain (hd : 0 < d) (r : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ z ∈ sheet C K w r, ‖f z.1 z.2‖)^2 ≤
    32*C*K * square C w r d (mark C K) f := by
  refine (Pairs.cauchy ..).trans ?_
  exact (mul_le_mul (sheet_card h.cp.le h.kp.le w r) (h.shadow hd r f)
    (by positivity) (mul_nonneg (mul_nonneg (by norm_num) h.cp.le) h.kp.le)).trans_eq (by ring)

end Deck

end
end
end Collisions.Switch
