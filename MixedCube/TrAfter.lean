module

public import MixedCube.TrConvolve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Terms with a distinguished long factor -/

namespace Collisions.Transfer
open Finset Real Filter Progressions
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open FreeNumerator (Segment Logs Scale box upto cover cover_mem cover_pos mem_box mem_upto card_box dyads)
open FreeNumerator.HB (Fn ones ones_at)
open FreeNumerator.Conduct (chiDelta)
open Complements.Central (tau Cover in_box)
open PrimeVariance (DC)
variable {ι κ : Type*} {S : Finset ι} {I J R₀ : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z μ η γ ρ σ τ₀ u v : ℝ}
    {q r c d a b i j k l m n p e h o : ℕ} {a₁ a₂ : ℤ}
    {f g f₁ f₂ g₁ g₂ : Fn} {α β : ℕ → ℂ}
    {T T₁ T₂ : Test} {w w' : ℝ × ℕ} {χ : DC q}
variable {a₀ b₀ : ι → Fn} {t₀ : ι → ℝ × ℕ} {u₀ v₀ : ι → ℝ} {S₁ : Finset (ι → ℝ × ℕ)}
variable {h₁ h₂ : ℕ} {S₂ S₃ : Finset ℕ}
    {B₁ B₂ D₁ D₂ E₁ E₂ : ℝ} {a₃ a₄ : ℤ} {F₀ G₀ : ℕ → ℝ}
variable {μ₀ η₀ ε₀ : ℝ}
variable {φ φ₁ φ₂ : ℝ → ℕ → ℕ → ℂ} {χ₁ χ₂ : DC q}
variable {v₁ v₂ : ι → ℝ} {a₁' : ι → Fn}
open FreeNumerator.HB (muSmall logWeight truncation row Slot)
open scoped ArithmeticFunction
open FreeNumerator.Conduct (pool mem_pool window in_window)
open DirichletCharacter (conductor conductor_one)
open FreeNumerator (delta)
open PrimeVariance.Mixed (SharpTwists centred pole)
variable {ψ ψ₁ ψ₂ : ℝ → ℝ → ℕ → ℕ → ℝ} {β₁ β₂ : ℝ} {g₀ : ℝ → ℝ → ℝ}
open FreeNumerator (sum_pos_bound sieve_identity mu_bound split_factors sum_upto_mul upto_pos)
open FreeNumerator.Conduct (lift_sum twistI)

theorem long_twist (hd : 0 < D) (hy : 0 ≤ y) (hu : y ≤ X) (hw : 0 ≤ W)
    (ht : ∀ t : ℝ, 0 ≤ t → ‖∑ n ∈ upto t, χ n‖ ≤ W)
    (ha : 0 ≤ A) (hf : ∀ n : ℕ, (n:ℝ) ≤ X → |f n| ≤ A) :
    ‖twist (f * after ⌊D⌋₊) χ y‖ ≤ (X/D)*(A*(2*W)) := by
  have hp := hy.trans hu
  rw [twist_mul hy]
  refine (norm_sum_le ..).trans ?_
  have he (n : ℕ) (hn : n ∈ upto y) :
      ‖(f n:ℂ)*χ n*twist (after ⌊D⌋₊) χ (y/n)‖ ≤
        if (n:ℝ) ≤ X/D then A*(2*W) else 0 := by
    obtain ⟨hl,hh⟩ := (mem_upto hy).mp hn
    rw [after_twist hd.le (by positivity)]
    split
    · rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      refine mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans
        (hf n (hh.trans hu))) ?_ (norm_nonneg _) ha
      rw [two_mul]
      exact (norm_sub_le ..).trans (add_le_add (ht _ (by positivity)) (ht _ (by positivity)))
    next h =>
      have hh' : y/n ≤ D := by
        rw [div_le_iff₀ (by positivity),mul_comm]
        exact hu.trans ((div_lt_iff₀ hd).mp (not_le.mp h)).le
      rw [min_eq_right hh',sub_self,mul_zero,norm_zero]
  refine (sum_le_sum he).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card (show
    (upto y).filter (fun n : ℕ => (n:ℝ) ≤ X/D) ⊆ upto (X/D) from fun n h =>
      (mem_upto (by positivity)).mpr ⟨upto_pos (mem_filter.mp h).1,(mem_filter.mp h).2⟩))).trans
        (FreeNumerator.upto_card (by positivity))) (by positivity)

end
end
end Collisions.Transfer
