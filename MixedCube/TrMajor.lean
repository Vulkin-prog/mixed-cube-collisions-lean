module

public import MixedCube.TrSupports
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # An absolute majorant independent of the number of cells -/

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

theorem convolution_le (hf : ∀ i : ι, ∀ n : ℕ, |a₀ i n| ≤ b₀ i n) (S : Finset ι) (n : ℕ) :
    |(∏ i ∈ S, a₀ i) n| ≤ (∏ i ∈ S, b₀ i) n := by
  induction S using Finset.induction_on generalizing n with
  | empty => simp only [prod_empty,ArithmeticFunction.one_apply];split <;> simp
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi,ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun z _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (hf i _) (ih _) (abs_nonneg _) ((abs_nonneg _).trans (hf i _))

def divisor (k : ℕ) := ones^k

theorem divisor_bound (hx : Ambient X ε) (hn : (n:ℝ) ≤ X) (k : ℕ) :
    |divisor k n| ≤ (X^ε)^(2*k) := by
  have hh : ∀ _i : Fin k, ∀ m : ℕ, (m:ℝ) ≤ X^640 → |ones m| ≤ X^ε := by
    intro _ m _
    by_cases hm : m = 0
    · simpa [hm] using hx.logs.pos.le
    rw [ones_at (Nat.pos_of_ne_zero hm),abs_one]
    exact hx.logs.one
  have hn' := hn.trans (le_self_pow₀ hx.one (by decide : (640:ℕ) ≠ 0))
  simpa only [prod_const,card_univ,Fintype.card_fin,divisor] using
    FreeNumerator.HB.product_bound hx.scale hn' univ (fun _ : Fin k => ones) hh

variable [Fintype ι]

theorem mesh_majorant (ha : ∀ i n, |a₀ i n| ≤ 1) (hn : (n:ℝ) ≤ X) (h : ℕ) :
    ∑ t ∈ grid ι X h, |tile h t a₀ n| ≤ divisor (Fintype.card ι) n := by
  have hh (t : ι → ℝ × ℕ) (i : ι) (m : ℕ) :
      |portion h (t i) (a₀ i) m| ≤ portion h (t i) ones m := by
    rw [portion_at,portion_at]
    split
    next hi => rw [ones_at (cell_pos hi)];exact ha _ _
    simp
  have he := exact_tiles h (fun _ : ι => ones) hn
  rw [prod_const,card_univ] at he
  rw [divisor,he]
  exact sum_le_sum fun t _ => convolution_le (hh t) _ _

end
end
end Collisions.Transfer
