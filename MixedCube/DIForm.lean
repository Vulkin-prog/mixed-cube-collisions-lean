module

public import MixedCube.AtomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The form of the corrected Deshouillers–Iwaniec inequality used below -/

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

def wide (R : ℝ) := Icc 1 (⌈5*R⌉₊)

def interval (U : ℝ) := (Icc 1 ⌊2*U⌋₊).filter fun u : ℕ => U ≤ (u:ℝ)

def signed (neg : Bool) (k : ℕ) : ℤ := if neg then -(k:ℤ) else k

def kernel (ψ : ℕ → ℝ) (R : ℝ) (u v : ℕ) (s : ℤ) :=
  ∑ t ∈ wide R, ∑ r ∈ wide R,
    if (r*u).Coprime (t*v) then (ψ t:ℂ) * (ψ r:ℂ) * spin (r*u) (t*v) s else 0

def ks (U V T R : ℝ) :=
  R*V*(U*V+T)*(R+R*U) + R^2*R*V*Real.sqrt ((U*V+T)*U) + R^2*T*U

structure Weight (R : ℝ) (ψ : ℕ → ℝ) : Prop where
  bounds : ∀ i, 0 ≤ ψ i ∧ ψ i ≤ 1
  full : ∀ i ∈ box R, ψ i = 1

structure Spectral (X Z R : ℝ) (ψ : ℕ → ℝ)  : Prop extends Weight R ψ where
  estimate : ∀ (U V T : ℝ), 2 ≤ U → 1 ≤ V → 1 ≤ T → U ≤ X → V ≤ X → T ≤ X^(4/5:ℝ) →
    ∀ (neg : Bool) (β : ℕ → ℕ → ℤ → ℂ),
    ‖∑ u ∈ interval U, ∑ v ∈ interval V, ∑ k ∈ interval T,
        β u v (signed neg k) * kernel ψ R u v (signed neg k)‖^2 ≤
      Z * ks U V T R * (∑ u ∈ interval U, ∑ v ∈ interval V, ∑ k ∈ interval T,
        ‖β u v (signed neg k)‖^2)

def SpectralRange (X Z : ℝ) :=
  ∀ R, X^(49/100:ℝ) ≤ R → R ≤ X → ∃ ψ, Spectral X Z R ψ

theorem ks_pos (hu : 0 ≤ U) (hv : 0 ≤ V) (ht : 0 ≤ T) (hr : 0 ≤ R) :
    0 ≤ ks U V T R := by unfold ks;positivity

end
end
end Collisions.Marked
