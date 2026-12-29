module

public import MixedCube.TrBefore
public import MixedCube.TrAfter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A geometric identity that isolates one long coordinate -/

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

def cofactor (j : ℕ) (D : ℝ) : Fn :=
  ∑ i ∈ range j, ones^i * before D ^ (j-1-i)

theorem divisor_split (j : ℕ) (D : ℝ) :
    divisor j = before D ^ j + cofactor j D * after ⌊D⌋₊ := by
  have he := geom_sum₂_mul ones (before D) j
  rw [show ones - before D = after ⌊D⌋₊ by unfold before;abel] at he
  rw [divisor,cofactor,he];abel

theorem before_le (hd : 0 ≤ D) (n : ℕ) : |before D n| ≤ ones n := by
  rcases Nat.eq_zero_or_pos n with h|h
  · simp [h]
  rw [before_apply hd h,ones_at h]
  split <;> norm_num

theorem short_power (hd : 0 ≤ D) (j n : ℕ) :
    |(before D ^ j) n| ≤ (ones^j) n := by
  simpa only [prod_const,card_univ,Fintype.card_fin] using convolution_le
    (a₀:=fun _ : Fin j => before D) (b₀:=fun _ => ones) (fun _ => before_le hd) univ n

theorem cofactor_bound (hx : Ambient X ε) (hd : 0 ≤ D) (hn : (n:ℝ) ≤ X) (j : ℕ) :
    |cofactor j D n| ≤ (j:ℝ)*(X^ε)^(2*j) := by
  have hp := hx.xp
  unfold cofactor
  rw [_root_.sum_apply]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have hi (i : ℕ) (hi : i ∈ range j) :
      |(ones^i * before D ^ (j-1-i)) n| ≤ (X^ε)^(2*j) := by
    refine le_trans (b:=(ones^i * ones^(j-1-i)) n) ?_ ?_
    · rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun p _ => ?_)
      have ht := (abs_nonneg _).trans (short_power hd i p.1)
      rw [abs_mul,abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left (short_power hd _ _) ht
    rw [← pow_add]
    refine (le_abs_self _).trans ((divisor_bound hx hn _).trans
      (pow_le_pow_right₀ hx.logs.one ?_))
    have := mem_range.mp hi
    omega
  simpa only [card_range] using sum_pos_bound hi

theorem twist_add (f g : Fn) (χ : DC q) (y : ℝ) :
    twist (f+g) χ y = twist f χ y + twist g χ y := by
  simp only [twist_eq,_root_.add_apply,Complex.ofReal_add,add_mul,sum_add_distrib]

end
end
end Collisions.Transfer
