module

public import MixedCube.DoubleMode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Opening the smoothed second square into three spectral coordinates -/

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
open FreeNumerator (e_add e_sub e_neg e_std e_eq_of_mod e_zero norm_e phase_add phase_sub phase_neg
  phase_norm phase_nat_mul)
variable {s₁ s₂ : ℤ} {T₁ T₂ : Finset ℤ} {n₀ j₀ j₁ k₀ l₀ a₀ t₀' : ℕ}
variable {b₁ b₂ c₁ c₂ d₀ e₀ g₀ v₀ p₀ q₀ u₀ r₀ : ℕ} {a₁ a₂ η₁ η₂ : ℤ}
variable {τ : Tag} {row col row' col' : ℕ × ℕ}
variable {Λ₀ : ℕ × ℕ → ℂ}
variable {Rows Cols : Finset (ℕ × ℕ)} {α₀ β₀ : ℕ × ℕ → ℂ}
variable {x₀ y₀ x₁ y₁ : Atom} {Atoms : Finset Atom} {f₀ : Atom → ℂ}
variable {ψ₀ : ℕ → ℝ} {β₁ : ℕ → ℕ → ℤ → ℂ}
open FreeNumerator (e_reduce e_dvd)
variable {p₁ p₂ : Atom × Atom} {Pairs : Finset (Atom × Atom)}
variable {m₀ m₁ : Mode} {Ω : Finset Mode}

def raw (a : ℤ) (τ : Tag) (A : Finset Atom) (f : Atom → ℂ) (z : ℕ × ℕ) :=
  ∑ x ∈ A, f x * term a τ z.2 z.1 x

def dim (ψ : ℕ → ℝ) (z : ℕ × ℕ) := ψ z.1 * ψ z.2

def second (a : ℤ) (τ : Tag) (A : Finset Atom) (f : Atom → ℂ) (R : ℝ) (ψ : ℕ → ℝ) :=
  ∑ z ∈ wide R ×ˢ wide R, dim ψ z * ‖raw a τ A f z‖^2

def pairWeight (f : Atom → ℂ) (p : Atom × Atom) := f p.1 * conj (f p.2)

def response (R : ℝ) (ψ : ℕ → ℝ) (w : Mode) := kernel ψ R w.1 w.2.1 w.2.2

def responseSum (a : ℤ) (τ : Tag) (S : Finset (Atom × Atom)) (f : Atom → ℂ)
    (R : ℝ) (ψ : ℕ → ℝ) := ∑ p ∈ S, pairWeight f p * response R ψ (mode τ a p)

theorem Weight.nonneg (h : Weight R ψ₀) (z : ℕ × ℕ) : 0 ≤ dim ψ₀ z :=
  mul_nonneg (h.bounds _).1 (h.bounds _).1

theorem Weight.second_nonneg (h : Weight R ψ₀) :
    0 ≤ second a τ Atoms f₀ R ψ₀ :=
  sum_nonneg fun z _ => mul_nonneg (h.nonneg z) (sq_nonneg _)

theorem response_eq (R : ℝ) (ψ : ℕ → ℝ) (w : Mode) :
    response R ψ w = ∑ z ∈ wide R ×ˢ wide R, (dim ψ z:ℂ)*dual z.2 z.1 w := by
  simp only [response,kernel,sum_product,dim,Complex.ofReal_mul,dual,mul_ite,mul_zero]

theorem Valid.raw_eq (h : Valid τ N W n Atoms) (ht : 0 < row.1) :
    ((‖raw a τ Atoms f₀ row‖^2:ℝ):ℂ) =
      ∑ p ∈ Atoms ×ˢ Atoms, pairWeight f₀ p * dual row.2 row.1 (mode τ a p) := by
  rw [Complex.ofReal_pow,← Complex.mul_conj',raw,map_sum,sum_product,sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [map_mul,← h.pair_term hx hy ht]
  unfold pairWeight
  ring

theorem Valid.second_eq (h : Valid τ N W n Atoms) :
    (second a τ Atoms f₀ R ψ₀:ℂ) = responseSum a τ (Atoms ×ˢ Atoms) f₀ R ψ₀ := by
  unfold second responseSum
  rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_mul,response_eq,mul_sum]
  rw [sum_comm (s:=Atoms ×ˢ Atoms)]
  refine sum_congr rfl fun z hz => ?_
  rw [h.raw_eq (mem_Icc.mp (mem_product.mp hz).1).1,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end
end
end Collisions.Marked
