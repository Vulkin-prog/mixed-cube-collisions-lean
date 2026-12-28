module

public import MixedCube.CleanSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Linearising the dyad and removing the long coefficient -/

namespace Collisions.Marked
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto ray ch l2)
open FreeNumerator.Conduct (pool mem_pool zeta chiDelta lifted)
open DirichletCharacter
open Complements.Central (tau Point Cover same target target_coe target_unit inside in_box below_power)
open Collisions.Progressions (Ambient Between Near Inner Small)
variable {ι κ μ : Type*} {p q c d j k l r i w z f m n g b u v t e L₀ D₀ q₁ q₂ r₁ r₂ n₁ n₂ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ ν ω σ x y ζ t₁ t₂ : ℝ} {a s s' : ℤ}
    {F G : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {E : Finset ι} {f₁ f₂ : ι → ℂ}


open Collisions.Progressions (rawTest Test test test_apply onSet onSet_apply span count_class)
open Collisions.Progressions (weighted weighted_apply)
open Complements.Central (divisor_totient tau_one)
variable {P P' : Test}
open FreeNumerator (mem_box card_box)
variable {s₀ t₀ : ℕ × ℕ} {w₀ w₁ : Quad} {S₀ T₀ : Finset Quad}
    {E₀ : Finset (ℕ × ℕ)} {b₀ : ι → ℕ} {c₀ : Quad → ℂ}
open Progressions (Thin large_squares)
open Progressions (pair pair_apply common)
variable {Λ : ℕ → ℂ}

def form (a : ℤ) (W : ℝ) (I : Finset ℕ) (N : ℝ) (Λ G : ℕ → ℂ) (m : ℕ) :=
  ∑ q ∈ I, Λ q * ∑ u ∈ box N, G u * chiDelta W q (target a q) (u*m)

def total (P : Test) (a : ℤ) (W : ℝ) (I : Finset ℕ) :=
  ∑ q ∈ I, ‖P (chiDelta W q (target a q))‖

def admissible (a : ℤ) (Q : ℝ) := (box Q).filter fun q : ℕ => IsCoprime (q:ℤ) a

theorem admissible_sum (P : Test) (a : ℤ) (W Q : ℝ) :
    ∑ q ∈ box Q, common P a 1 W q = total P a W (admissible a Q) := by
  simp only [total,admissible,sum_filter,common,one_mul]
  exact sum_congr rfl fun q _ => by simp

theorem linearise (M N : ℝ) (F G : ℕ → ℂ) (a : ℤ) (W : ℝ) (I : Finset ℕ) :
    ∃ Λ : ℕ → ℂ, (∀ q, ‖Λ q‖ ≤ 1) ∧ total (pair M N F G) a W I =
      ‖∑ m ∈ box M, F m * form a W I N Λ G m‖ := by
  let f (q : ℕ) := pair M N F G (chiDelta W q (target a q))
  refine ⟨fun q => aim (f q),fun q => aim_bound _, ?_⟩
  rw [← show ‖∑ q ∈ I, aim (f q) * f q‖ = total (pair M N F G) a W I from aim_sum _ _]
  congr 1
  change ∑ q ∈ I, aim (f q) * pair M N F G (chiDelta W q (target a q)) = _
  simp only [form,pair_apply,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => sum_congr rfl fun q _ => ?_
  exact sum_congr rfl fun n _ => by rw [mul_comm n m];ring

theorem first_square (hm : 0 ≤ M) (hf : Point M Z F) (R : ℕ → ℂ) :
    ‖∑ m ∈ box M, F m * R m‖^2 ≤ 2*M*Z^2 * ∑ m ∈ box M, ‖R m‖^2 := by
  have he := norm_sum_le (box M) (fun m => F m * R m)
  simp only [norm_mul] at he
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
    ((sum_mul_sq_le_sq_mul_sq (box M) _ _).trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (sum_le_sum (g:=fun _ => Z^2) (fun i hi =>
    pow_le_pow_left₀ (norm_nonneg _) (hf i hi) 2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_box hm) (by positivity)

end
end
end Collisions.Marked
