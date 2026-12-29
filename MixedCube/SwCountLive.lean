module

public import MixedCube.SwDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # All nonzero frequencies including equal short variables -/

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

theorem toll_sum (hx : Ambient X ε) (hr : 0 ≤ R) (hl : 0 ≤ L)
    (hu : 2*L ≤ X^20) (hr' : R ≤ X^ε * √L) :
    ∑ r ∈ upto R, ∑ l ∈ box L, ∑ m ∈ box L, toll r l m ≤ 8*L^2*(X^ε)^2 := by
  have hp := hx.xp
  rw [sum_comm]
  refine le_trans (b:=∑ _ ∈ box L, 4*L*(X^ε)^2) (sum_le_sum ?_) ?_
  · intro l hl'
    have ⟨hlp,hlu⟩ := boxed hl hl'
    rw [sum_comm]
    refine le_trans (b:=∑ m ∈ box L, (X^ε * (l.gcd m:ℝ) +
      if m = l then 2*L*X^ε else 0)) (sum_le_sum ?_) ?_
    · intro m hm
      by_cases he : m = l
      · subst m
        simp only [toll,ite_true,Nat.gcd_self,Nat.ModEq.refl,sum_const,nsmul_eq_mul]
        refine le_add_of_nonneg_of_le (by positivity) ?_
        refine (mul_le_mul ((Progressions.upto_card hr).trans hr')
          (Real.sqrt_le_sqrt hlu) (by positivity) (by positivity)).trans ?_
        rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
        have h : √(2:ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
        calc
          _ ≤ X^ε*√L*(2*√L) := by gcongr
          _ = 2*L*X^ε := by nlinarith [congrArg (fun y => X^ε*y) (Real.sq_sqrt hl)]
      exact le_add_of_le_of_nonneg (count_diff hx hlp (hlu.trans hu) ((boxed hl hm).2.trans hu)
        (Ne.symm he)) (by simp [he])
    rw [sum_add_distrib,← mul_sum,sum_ite_eq',ite_eq_left hl']
    have htt := mul_le_mul_of_nonneg_left (sum_box_gcd hx hl hlp (hlu.trans hu)) (show 0 ≤ X^ε by positivity)
    have hh := mul_le_mul_of_nonneg_left (show 1 ≤ X^ε by linarith [hx.two])
      (show 0 ≤ 2*L*X^ε by positivity)
    linarith
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (FreeNumerator.card_box hl) (by positivity)).trans_eq (by ring)

end
end
end Collisions.Switch
