module

public import MixedCube.TrPrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Splitting the first factor in a truncated Dirichlet convolution -/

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

def twist (f : Fn) (χ : DC q) (y : ℝ) := readChar (probe (upto y) f) χ

theorem twist_eq (f : Fn) (χ : DC q) (y : ℝ) :
    twist f χ y = ∑ n ∈ upto y, (f n:ℂ)*χ n := rfl

theorem probe_mul (hy : 0 ≤ y) (f g : Fn) (u : ℕ → ℂ) :
    probe (upto y) (f*g) u = ∑ d ∈ upto y, (f d:ℂ)*probe (upto (y/d)) g (fun m => u (d*m)) := by
  have he (n : ℕ) : ((f*g) n:ℂ) * u n =
      ∑ d ∈ n.divisors, (f d:ℂ)*g (n/d)*u n := by
    rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun a b => f a*g b),
      Complex.ofReal_sum,sum_mul]
    exact sum_congr rfl fun d _ => by rw [Complex.ofReal_mul]
  simp only [probe_apply,he]
  rw [split_factors hy (fun n d => (f d:ℂ)*g (n/d)*u n)]
  refine sum_congr rfl fun d hd => ?_
  simp only [Nat.mul_div_cancel_left _ (upto_pos hd),mul_sum,mul_assoc]

theorem twist_mul (hy : 0 ≤ y) (f g : Fn) (χ : DC q) :
    twist (f*g) χ y = ∑ n ∈ upto y, (f n:ℂ)*χ n*twist g χ (y/n) := by
  unfold twist readChar
  rw [probe_mul hy]
  simp only [probe_apply,Nat.cast_mul,map_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def before (D : ℝ) : Fn := ones - after ⌊D⌋₊

theorem before_apply (hd : 0 ≤ D) (hn : 0 < n) :
    before D n = if (n:ℝ) ≤ D then 1 else 0 := by
  change ones n - after ⌊D⌋₊ n = _
  simp only [ones_at hn,after_apply,Nat.floor_lt hd]
  split <;> split <;> linarith

theorem after_twist (hd : 0 ≤ D) (hy : 0 ≤ y) (χ : DC q) :
    twist (after ⌊D⌋₊) χ y =
      (∑ n ∈ upto y, χ n) - ∑ n ∈ upto (min D y), χ n := by
  rw [← cells_diff (min_le_right D y),twist_eq]
  simp only [after_apply,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,
    ite_mul,one_mul,zero_mul,← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext n
  rw [mem_filter,mem_upto hy,mem_cells (le_min hd hy) (min_le_right ..),Nat.floor_lt hd]
  rw [min_lt_iff]
  have hs : (0:ℝ) < ↑n ↔ 0 < n := Nat.cast_pos
  grind

end
end
end Collisions.Transfer
