module

public import MixedCube.SwBill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Weighted estimates for submatrices with arbitrary bounded coefficients -/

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
    {q r c d v u w p i j k l m n b g h e f a o : ℕ} {a₁ a₂ k₁ k₂ o₁ o₂ : ℤ}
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

def Bound (C : ℝ) (I : Finset ℕ) (b w r d n : ℕ) (o a t : ℤ)
    (S : Finset (ℕ × ℕ)) (D F : ℝ) :=
  ∀ p ∈ S, ∀ q ∈ S, (r:ℝ)*‖gram C I b w r d n o a t p q‖ ≤ (1+(w:ℝ))*bill I D F r p q

theorem Bound.dominate (h : Bound C I b w r d n o₁ a₁ k₁ S₂ D F)
    (ha : ∀ p ∈ S₂, ‖A₀ p‖ ≤ 1) (hs : S₂ ⊆ S₃) (hd : 0 ≤ D) (hf : 0 ≤ F) :
    (r:ℝ) * square C w r d n (piece I S₂ A₀ b w r o₁ a₁ k₁) ≤
      (1+(w:ℝ)) * ∑ p ∈ S₃, ∑ q ∈ S₃, bill I D F r p q := by
  have ht := square_nonneg C w r d n (piece I S₂ A₀ b w r o₁ a₁ k₁)
  have he := congrArg (‖·‖) (gram_expansion C I S₂ A₀ b w r d n o₁ a₁ k₁)
  rw [Complex.norm_real,Real.norm_of_nonneg ht] at he
  rw [he]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)).trans ?_
  have hsub : (∑ p ∈ S₂, ∑ q ∈ S₂, bill I D F r p q) ≤ ∑ p ∈ S₃, ∑ q ∈ S₃, bill I D F r p q :=
    (sum_le_sum fun p _ => sum_le_sum_of_subset_of_nonneg hs (fun q _ _ => bill_nn hd hf I r p q)).trans
      (sum_le_sum_of_subset_of_nonneg hs fun p _ _ => sum_nonneg fun q _ => bill_nn hd hf I r p q)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsub (by positivity))
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun p hp => ?_
  refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)).trans ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun q hq => ?_
  rw [norm_mul,norm_mul,RCLike.norm_conj]
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_left (norm_nonneg _) (ha p hp)).trans (ha q hq))) (by positivity)) (h p hp q hq)

end
end
end Collisions.Switch
