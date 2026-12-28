module

public import MixedCube.SharedSpin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The pair of atoms indexed by its three spectral coordinates -/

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

abbrev Mode := ℕ × ℕ × ℤ
variable {p₁ p₂ : Atom × Atom} {Pairs : Finset (Atom × Atom)}

def bc (τ : Tag) (p : ℕ × ℕ) := τ.b p * τ.c p

def crossTerm (τ : Tag) (x y : Atom) : ℤ :=
  x.2 * τ.slope x.1 * (bc τ y.1)

def freq (τ : Tag) (a : ℤ) (x y : Atom) : ℤ :=
  a * (crossTerm τ x y - crossTerm τ y x)

def sideU (τ : Tag) (x y : Atom) := τ.D * τ.c x.1 * τ.c y.1

def sideV (τ : Tag) (x y : Atom) := τ.b x.1 * τ.b y.1

def mode (τ : Tag) (a : ℤ) (p : Atom × Atom) : Mode :=
  (sideU τ p.1 p.2,sideV τ p.1 p.2,freq τ a p.1 p.2)

def single (τ : Tag) (r t : ℕ) (x : Atom) :=
  (τ.D * (τ.c x.1 * r)).Coprime (τ.b x.1 * t)

def term (a : ℤ) (τ : Tag) (r t : ℕ) (x : Atom) :=
  if single τ r t x then
    spin (τ.D*(τ.c x.1*r)) (τ.b x.1*t) (x.2*(a*τ.slope x.1)) else 0

def dual (r t : ℕ) (m : Mode) :=
  if (r*m.1).Coprime (t*m.2.1) then spin (r*m.1) (t*m.2.1) m.2.2 else 0

theorem Valid.joint (h : Valid τ N W n Atoms) (hx : x₀ ∈ Atoms) (hy : y₀ ∈ Atoms) :
    (r*sideU τ x₀ y₀).Coprime (t*sideV τ x₀ y₀) ↔
      single τ r t x₀ ∧ single τ r t y₀ := by
  have he := (h.cross _ hx _ hy).symm
  have he' := (h.cross _ hy _ hx).symm
  simp only [single,sideU,sideV,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right]
  tauto

theorem Valid.pair_term (h : Valid τ N W n Atoms) (hx : x₀ ∈ Atoms) (hy : y₀ ∈ Atoms)
    (ht : 0 < t) (r : ℕ) (a : ℤ) :
    term a τ r t x₀ * conj (term a τ r t y₀) = dual r t (mode τ a (x₀,y₀)) := by
  change _ = if (r*sideU τ x₀ y₀).Coprime (t*sideV τ x₀ y₀) then
    spin (r*sideU τ x₀ y₀) (t*sideV τ x₀ y₀) (Marked.freq τ a x₀ y₀) else 0
  have hh := h.joint (r:=r) (t:=t) hx hy
  by_cases hc : (r*sideU τ x₀ y₀).Coprime (t*sideV τ x₀ y₀)
  · simp only [term,ite_eq_left (hh.mp hc).1,ite_eq_left (hh.mp hc).2]
    rw [ite_eq_left hc]
    rw [spin_double ht (h.col _ hx).bp (h.col _ hy).bp hc]
    unfold sideU sideV Marked.freq crossTerm bc
    push_cast
    congr 1
    ring
  unfold term
  rw [ite_eq_right hc]
  have hn := mt hh.mpr hc
  split_ifs <;> simp_all

end
end
end Collisions.Marked
