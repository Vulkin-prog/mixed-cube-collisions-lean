module

public import MixedCube.DeterminantGates
public import MixedCube.PatternBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A hyperplane on a determinant surface, including its singular slices -/

namespace Collisions.Determinant
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable {q g e c r₀ : ℕ} {u t s D₀ : ℤ} {T A C K₀ E ρ Z I P : ℝ} {β α w v : Point}

variable {G : Finset Gate} {b₁ : Gate} {Ω : Finset Point} {ω : Point → Point} {Q : Quad p}

variable {I₁ I₂ : Finset ι} {r₁ r₂ r₃ r₄ f₁ f₂ : ι → ℤ}
  {c₁ c₂ c₃ c₄ l₀ η₀ : ℤ} {Λ : Finset (Point × Point)}


theorem partition_count (P : ι → Prop) [DecidablePred P]
    (ha : ∀ J ⊆ I₁, (∀ i ∈ J, P i) → (J.card:ℝ) ≤ A)
    (hb : ∀ J ⊆ I₁, (∀ i ∈ J, ¬ P i) → (J.card:ℝ) ≤ B) :
    (I₁.card:ℝ) ≤ A+B := by
  rw [← card_filter_add_card_filter_not (s := I₁) P,Nat.cast_add]
  exact add_le_add (ha _ (filter_subset _ _) fun _ hi => (mem_filter.mp hi).2)
    (hb _ (filter_subset _ _) fun _ hi => (mem_filter.mp hi).2)

theorem product_choices (hb : Budget Y T) (hk : Ways I₁ r₄ R)
    (hfix : ∀ i ∈ I₁, ∀ j ∈ I₁, r₄ i = r₄ j → f₁ i*f₂ i = f₁ j*f₂ j)
    (hs : ∀ i ∈ I₁, |((f₁ i*f₂ i:ℤ):ℝ)| ≤ Y^20)
    (hn : ∀ i ∈ I₁, f₁ i*f₂ i ≠ 0)
    (hin : ∀ i ∈ I₁, ∀ j ∈ I₁, r₄ i = r₄ j → f₁ i = f₁ j → f₂ i = f₂ j → i = j) :
    (I₁.card:ℝ) ≤ R*(2*T) := by
  have ht := hb.pos
  refine by_fibres hk (by positivity) ?_
  intro j hj S hs' he
  have hv := signed_ways (S := S) hb f₁ (hn j hj) (hs j hj) fun i hi => by
    rw [← hfix i (hs' hi) j hj (he i hi)]
    exact dvd_mul_right ..
  refine hv.finish fun i hi k hk ha => hin i (hs' hi) k (hs' hk)
    ((he i hi).trans (he k hk).symm) ha ?_
  have hd := hfix i (hs' hi) k (hs' hk) ((he i hi).trans (he k hk).symm)
  rw [← ha] at hd
  exact mul_left_cancel₀ (left_ne_zero_of_mul (hn i (hs' hi))) hd

def lhs (a c : ℤ) (x v : ι → ℤ) (i : ι) := a*x i + c*v i

def rhs (a b c d l D v : ℤ) := v*(a*l+(b*c-a*d)*v)-a^2*D

variable {i j : ι}

theorem level_product (hd : r₁ i*r₄ i-r₂ i*r₃ i = D₀)
    (he : c₁*r₁ i+c₂*r₂ i+c₃*r₃ i+c₄*r₄ i = l₀) :
    lhs c₁ c₃ r₂ r₄ i * lhs c₁ c₂ r₃ r₄ i = rhs c₁ c₂ c₃ c₄ l₀ D₀ (r₄ i) := by
  rw [← hd,← he,lhs,lhs,rhs];ring

theorem lhs_small (hy : 2 ≤ Y) (ha : |(c₁:ℝ)| ≤ Y^2) (hb : |(c₂:ℝ)| ≤ Y^2)
    (hx : |(r₁ i:ℝ)| ≤ Y^2) (hv : |(r₄ i:ℝ)| ≤ Y^2) :
    |(lhs c₁ c₂ r₁ r₄ i : ℝ)| ≤ Y^5 := by
  rw [lhs,← sub_neg_eq_add]
  exact narrow_diff hy (short_bound ha hx) (by rw [Int.cast_neg,abs_neg];exact short_bound hb hv)

theorem lhs_same (ha : c₁ ≠ 0) (hk : r₄ i = r₄ j)
    (he : lhs c₁ c₂ r₁ r₄ i = lhs c₁ c₂ r₁ r₄ j) : r₁ i = r₁ j := by
  rw [lhs,lhs,hk] at he
  exact mul_left_cancel₀ ha (add_right_cancel he)

end
end
end Collisions.Determinant
