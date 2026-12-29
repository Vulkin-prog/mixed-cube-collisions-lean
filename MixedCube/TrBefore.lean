module

public import MixedCube.TrConvolve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Terms in which all factors are short -/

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

theorem twist_one (χ : DC q) (y : ℝ) : ‖twist 1 χ y‖ ≤ 1 := by
  rw [twist_eq]
  by_cases hn : 1 ∈ upto y
  · rw [sum_eq_single_of_mem 1 hn]
    · simp
    intro n _ h
    simp [h]
  rw [sum_eq_zero]
  · simp
  intro n h
  simp [show n ≠ 1 by rintro rfl;contradiction]

theorem before_bound (hd : 0 ≤ D) (hy : 0 ≤ y) (χ : DC q) (j : ℕ) :
    ‖twist (before D ^ j) χ y‖ ≤ D^j := by
  induction j generalizing y with
  | zero => rw [pow_zero,pow_zero];exact twist_one ..
  | succ k ih =>
    rw [pow_succ',twist_mul hy,pow_succ']
    refine (norm_sum_le ..).trans ?_
    have he (n : ℕ) (hn : n ∈ upto y) :
        ‖(before D n:ℂ)*χ n*twist (before D ^ k) χ (y/n)‖ ≤
          if (n:ℝ) ≤ D then D^k else 0 := by
      rw [before_apply hd (upto_pos hn)]
      split
      · rw [Complex.ofReal_one,one_mul,norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (ih (by positivity))
      simp
    refine (sum_le_sum he).trans ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card (show
      (upto y).filter (fun n : ℕ => (n:ℝ) ≤ D) ⊆ upto D from fun n h =>
        (mem_upto hd).mpr ⟨upto_pos (mem_filter.mp h).1,(mem_filter.mp h).2⟩))).trans
          (FreeNumerator.upto_card hd)) (by positivity)

end
end
end Collisions.Transfer
