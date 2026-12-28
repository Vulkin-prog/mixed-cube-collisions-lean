module

public import MixedCube.ModeClashes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Counting collisions of two maps by their fibres -/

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
variable {c₃ c₄ : (Atom × Atom) × (Atom × Atom)}

variable {γ : Type*} [DecidableEq κ] [DecidableEq γ]

def bucket (E : Finset ι) (f : ι → κ) (i : κ) := E.filter fun x => f x = i

def equalitySet (E : Finset ι) (f : ι → κ) := (E ×ˢ E).filter fun z => f z.1 = f z.2

theorem bucket_total (E : Finset ι) (f : ι → κ) (S : Finset κ)
    (h : ∀ i ∈ E, f i ∈ S) :
    ∑ y ∈ S, ((bucket E f y).card:ℝ) = E.card := by
  rw [← Nat.cast_sum]
  exact congrArg Nat.cast (card_eq_sum_card_fiberwise (show Set.MapsTo f (↑E) ↑S from h)).symm

theorem bucket_le (E : Finset ι) (f : ι → κ) (S : Finset κ) :
    ∑ y ∈ S, ((bucket E f y).card:ℝ) ≤ E.card := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂:=E.image f))
    (fun _ _ _ => by positivity)) ?_
  exact (bucket_total _ _ _ (fun _ hi => mem_union_right _ (mem_image_of_mem f hi))).le

theorem equal_card (E : Finset ι) (f : ι → κ) :
    ((equalitySet E f).card:ℝ) = ∑ y ∈ E.image f, ((bucket E f y).card:ℝ)^2 := by
  rw [← bucket_total (equalitySet E f) (fun z => f z.1) (E.image f) (fun _ hz =>
    mem_image_of_mem _ (mem_product.mp (mem_filter.mp hz).1).1)]
  refine sum_congr rfl fun y _ => ?_
  have he : bucket (equalitySet E f) (fun z => f z.1) y = bucket E f y ×ˢ bucket E f y := by
    ext z
    simp only [bucket,equalitySet,mem_filter,mem_product]
    grind
  rw [he,card_product,Nat.cast_mul,sq]

theorem bucket_square (E : Finset ι) (f : ι → κ) :
    (E.card:ℝ)^2 ≤ (E.image f).card * ((equalitySet E f).card:ℝ) := by
  have he := sum_mul_sq_le_sq_mul_sq (E.image f) (fun _ => (1:ℝ))
    (fun y => ((bucket E f y).card:ℝ))
  rw [equal_card]
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,
    bucket_total E f _ (fun _ hi => mem_image_of_mem _ hi)] using he

theorem buckets_bound (E : Finset ι) (f : ι → κ) (g : ι → γ) (S : Finset κ)
    (ha : 0 ≤ A) (hh : ∀ y, (((bucket E f y).image g).card:ℝ) ≤ A) :
    ∑ y ∈ S, ((bucket E f y).card:ℝ)^2 ≤ A *
      ((equalitySet E (fun i => (f i,g i))).card:ℝ) := by
  let R := equalitySet E (fun i => (f i,g i))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bucket_le R (fun z => f z.1) S) ha)
  rw [mul_sum]
  refine sum_le_sum fun y _ => (bucket_square _ g).trans (mul_le_mul
    (hh y) (Nat.cast_le.mpr (card_le_card ?_)) (by positivity) ha)
  intro z hz
  simp only [bucket,R,equalitySet,mem_filter,mem_product,Prod.mk.injEq] at hz ⊢
  grind

end
end
end Collisions.Marked
