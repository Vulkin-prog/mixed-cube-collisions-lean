module

public import MixedCube.LiveFit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # The two possible orders of a repeated pair of directions -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ μ : Type*} {s₀ t₀ : Finset ι} {f : ι → κ} {g₀ : ι → μ}
  {a b c d p q r s t u v g k l m n z e j h : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ S ρ : ℝ} {p₀ m₀ i₀ j₀ : ℕ}

variable {w : Stage} {e₁ e₂ e₃ : Link} {z₁ z₂ : Atom} {F ξ γ : ℤ → ℂ}
  {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
  {m₁ m₂ n₁ n₂ q₁ q₂ p₁ p₂ r₁ r₂ j₁ j₂ k₁ k₂ b₁ b₂ : ℤ}

variable {I₁ I₂ I₃ : Finset Link} {F₁ F₂ : Finset Atom} {w₁ w₂ : Stage}
  {l₁ l₂ u₁ u₂ s₁ s₂ t₁ t₂ : ℤ}

variable {o o₁ o₂ o₃ : Row} {O O₁ O₂ : Finset Row} {r₀ : ℤ}

variable {D₂ D₃ D₄ : Finset (Row × Row)} {z₃ z₄ z₅ : Row × Row}
  {F₀ : ZMod p₀ → ℂ}

variable {i₁ i₂ : Code} {z₆ z₇ z₈ : Four} {D₅ D₆ D₇ : Finset Four} {e₀ c₀ : ℕ}


def repeats (π₁ π₂ : Pattern) :=
  (Amplification.parallel π₁.first π₂.first ∧ Amplification.parallel π₁.last π₂.last) ∨
    (Amplification.parallel π₁.last π₂.first ∧ Amplification.parallel π₁.first π₂.last)

def fresh (w : Stage) (G R : ℝ) :=
  (thirdPairs w G R).filter fun z => ¬repeats (pairTag w z.1) (pairTag w z.2)

theorem mem_fresh : z₆ ∈ fresh w G R ↔ z₆ ∈ thirdPairs w G R ∧
    ¬repeats (pairTag w z₆.1) (pairTag w z₆.2) := mem_filter

theorem repeated_patterns (h₁ : Live w G R z₃) (hb : Budget (w.Y^2) w.x)
    (hi : ∀ i ∈ I, Fits (w.Y^2) w.a (minor z₃) (Xcol z₃) (Zcol w z₃) i)
    (he : ∀ i ∈ I, repeats (pairTag w z₃) i) : (I.card:ℝ) ≤ 2*(2*w.x)^6 := by
  let S (A B : Point) := I.filter fun i => Amplification.parallel A i.first ∧ Amplification.parallel B i.last
  have hh (A B : Point) (ha : A ≠ 0) (hb' : B ≠ 0) : ((S A B).card:ℝ) ≤ (2*w.x)^6 := by
    refine pinned h₁.small hb (fun _ h => hi _ (mem_filter.mp h).1) ?_
    intro i hi' j hj
    have hu := (mem_filter.mp hi').2
    have hv := (mem_filter.mp hj).2
    exact ⟨parallel_chain ha hu.1 hv.1,parallel_chain hb' hu.2 hv.2⟩
  let π₀ := pairTag w z₃
  have hs : I ⊆ S π₀.first π₀.last ∪ S π₀.last π₀.first := by
    intro i h
    rcases he _ h with h'|h'
    · exact mem_union_left _ (mem_filter.mpr ⟨h,h'⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h,h'⟩)
  have hc := (card_le_card hs).trans (card_union_le _ _)
  rw [two_mul]
  refine le_trans (Nat.cast_le.mpr hc) ?_
  rw [Nat.cast_add]
  exact add_le_add (hh _ _ h₁.nonzero.1 h₁.nonzero.2) (hh _ _ h₁.nonzero.2 h₁.nonzero.1)

theorem repeated_partners (h₀ : Band w G R J) (hb : Budget (w.Y^2) w.x)
    (h₁ : Live w G R z₃) (hi : ∀ i ∈ D₅, i ∈ thirdPairs w G R)
    (hx : ∀ i ∈ D₅, i.1 = z₃)
    (he : ∀ i ∈ D₅, repeats (pairTag w z₃) (pairTag w i.2)) :
    (D₅.card:ℝ) ≤ 2*(2*w.x)^6 := by
  let f (z : Four) := pairTag w z.2
  have hh (i) (h : i ∈ D₅) : Live w G R i.2 ∧ code w i.2 = code w z₃ := by
    obtain ⟨_,hy,hd⟩ := mem_third.mp (hi i h)
    exact ⟨(mem_admitted.mp hy).1,hd.symm.trans (congrArg (code w) (hx i h))⟩
  have hu : Set.InjOn f (↑D₅) := by
    intro i h j hj hij
    exact Prod.ext ((hx _ h).trans (hx _ hj).symm)
      ((hh i h).1.recover (hh j hj).1 ((hh _ h).2.trans (hh _ hj).2.symm) hij)
  rw [← card_image_of_injOn hu]
  refine repeated_patterns h₁ hb ?_ ?_
  · intro j hj
    obtain ⟨i,h,rfl⟩ := mem_image.mp hj
    obtain ⟨hu,hv,hd⟩ := Code.mk.inj (hh _ h).2
    rw [← hu,← hv,← hd]
    exact (hh _ h).1.fits h₀
  intro j hj
  obtain ⟨i,h,rfl⟩ := mem_image.mp hj
  exact he _ h

end
end
end Collisions.Bilinear
