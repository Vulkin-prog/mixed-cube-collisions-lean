module

public import MixedCube.ModeDivision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Counting by a common key followed by a pair of divisors -/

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

theorem card_by [DecidableEq κ] {s : Finset κ} (f : ι → κ) (h : ∀ i ∈ E, f i ∈ s)
    (hc : ∀ j ∈ s, ((E.filter fun i => f i = j).card:ℝ) ≤ A) :
    (E.card:ℝ) ≤ s.card * A := by
  have he := sum_fiberwise_of_maps_to h (fun _ => (1:ℝ))
  have hi := sum_le_sum hc
  simp only [sum_const,nsmul_eq_mul,mul_one] at he hi
  rwa [← he]

theorem card_inj {s : Finset κ} {R : Type*} (T : Finset R) (f : ι → κ × R)
    (hi : ∀ i ∈ E, (f i).1 ∈ s ∧ (f i).2 ∈ T)
    (he : ∀ i ∈ E, ∀ j ∈ E, f i = f j → i = j) (ha : (s.card:ℝ) ≤ Z)
    (hb : (T.card:ℝ) ≤ Z) :
    (E.card:ℝ) ≤ Z^2 := by
  have hh : E.card ≤ (s ×ˢ T).card := card_le_card_of_injOn f
    (fun _ hh => mem_product.mpr (hi _ hh)) (fun {i} hi {j} hj => he i hi j hj)
  refine (Nat.cast_le.mpr hh).trans ?_
  rw [card_product,Nat.cast_mul,sq]
  exact mul_le_mul ha hb (by positivity) ((Nat.cast_nonneg _).trans ha)

theorem Valid.card (h : Valid τ N W n Atoms) (hn : 0 ≤ N) :
    (Atoms.card:ℝ) ≤ 8*N^2*n := by
  have hs : Atoms ⊆ (box N ×ˢ box N) ×ˢ band n := fun i hi =>
    mem_product.mpr ⟨(h.col i hi).clean.1,h.freq i hi⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  simp only [card_product,band_card,Nat.cast_mul,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity) (card_box hn))
    (by positivity)).trans_eq (by ring)

structure MassData (τ : Tag) (a : ℤ) (N W Z : ℝ) (n : ℕ) (Atoms : Finset Atom) : Prop
    extends Valid τ N W n Atoms where
  ne : a ≠ 0
  z : 1 ≤ Z
  np : 0 ≤ N
  wn : W ≤ N
  hn : (n:ℝ) ≤ N^2
  div : ∀ s : ℤ, s.natAbs ≤ 2*n → ∀ p : ℕ × ℕ, Column τ N W p →
    tau (s * bc τ p).natAbs ≤ Z
  product : ∀ x ∈ Atoms, ∀ y ∈ Atoms, tau (τ.b x.1*τ.b y.1) ≤ Z ∧
    tau (τ.c x.1*τ.c y.1) ≤ Z

def zeroes (τ : Tag) (a : ℤ) (S : Finset Atom) :=
  (S ×ˢ S).filter fun p => freq τ a p.1 p.2 = 0

def live (τ : Tag) (a : ℤ) (S : Finset Atom) :=
  (S ×ˢ S).filter fun p => freq τ a p.1 p.2 ≠ 0

end
end
end Collisions.Marked
