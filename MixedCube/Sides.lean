module

public import MixedCube.DyadicGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Rectangles as ordered lists, invariant under regrouping and permutation -/

namespace Collisions.Progressions
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto denom den_pos den_dvd ray ch recPhase l2 Ksum
  freeMax highSet)
open FreeNumerator.Conduct (pool mem_pool project coef mem_pos complete chiDelta zeta)
open DirichletCharacter

variable {ι κ : Type*} {p q c d b₀ l₀ m₀ n₀ t₀ j k l r i w z f m n h D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ : ℝ} {a b e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {F₀ G₀ : ZMod p → ℂ} {s : Finset ι} {v₁ v₂ : ι → ℂ}

open Complements.Central
variable {b₁ d₁ t x₀ a₀ e₀ : ℕ} {x y : ℝ} {S₀ : Finset ℤ}
    {f₁ f₂ : ℕ → ℂ} {χ₁ χ₂ : DC d} {ψ₁ ψ₂ : DC m}

variable {P P' : Test} {v₀ : ℕ → ℕ} {u₀ : ι → ℕ}

variable {M₀ N₀ R₀ R₁ Y₀ Z₀ ξ₀ β₀ α₀ γ γ₀ : ℝ} {P₁ P₂ P₃ : Test}
  {t₁ t₂ t₃ z₁ z₂ ν μ ξ₁ σ ω ζ τ θ₀ ρ₀ s₁ s₂ : ℝ}


structure Side where
  power : ℝ
  set : Finset ℕ
  coeff : ℕ → ℂ

def Side.value (u : Side) := onSet u.set u.coeff

def totalPower (p : List Side) := (p.map Side.power).sum

def productTest : List Side → Test
  | [] => atOne
  | r :: p => combine r.value (productTest p)

variable {r₁ r₂ r₃ r₄ r₅ r₆ : Side} {p p' p₁ p₂ p₃ p₄ p₀ p₅ : List Side}
    {k₀ l₁ : ℕ} {s₀ : ℝ}


@[simp] theorem power_nil : totalPower [] = 0 := rfl
@[simp] theorem power_cons (r : Side) (p : List Side) :
    totalPower (r::p) = r.power+totalPower p := by simp [totalPower]

@[simp] theorem power_append (p p' : List Side) :
    totalPower (p++p') = totalPower p + totalPower p' := by simp [totalPower]

theorem power_perm (h : p.Perm p') : totalPower p = totalPower p' := (h.map _).sum_eq

@[simp] theorem product_single (r : Side) : productTest [r] = r.value := by
  simp [productTest]

theorem product_append (p p' : List Side) :
    productTest (p++p') = combine (productTest p) (productTest p') := by
  induction p with
  | nil => simp [productTest]
  | cons r p ih => rw [List.cons_append,productTest,ih,productTest,combine_assoc]

theorem product_perm (h : p.Perm p') : productTest p = productTest p' := by
  induction h with
  | nil => rfl
  | cons a _ h => rw [productTest,productTest,h]
  | swap a b p => exact swap_onSet a.value (productTest p) b.set b.coeff
  | trans _ _ h h' => exact h.trans h'

theorem power_nn (h : ∀ r ∈ p, 0 ≤ r.power) : 0 ≤ totalPower p :=
  List.sum_nonneg fun _ ha => by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    exact h _ hr

def IntervalSide (X : ℝ) (r : Side) :=
  ∃ J, Segment (X^r.power) J ∧ r.value = onSet J 1

structure SideOK (X ξ : ℝ) (r : Side) : Prop where
  pos : 0 ≤ r.power
  weights : Strip r.value (X^r.power) (2*X^r.power) (X^ξ)
  free : 16/100 ≤ r.power → IntervalSide X r

structure Rectangle (X ξ : ℝ) (p : List Side) : Prop where
  mass : totalPower p = 1
  ok : ∀ r ∈ p, SideOK X ξ r

theorem Rectangle.perm (h : Rectangle X ξ p) (hp : p.Perm p') : Rectangle X ξ p' :=
  ⟨(power_perm hp).symm.trans h.mass,fun r hr => h.ok r (hp.mem_iff.mpr hr)⟩

end
end
end Collisions.Progressions
