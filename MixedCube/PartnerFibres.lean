module

public import MixedCube.PartnerMinors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Counting obstructed partners by their first or second row -/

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


def partnerPrice (w : Stage) := 2*w.x*(2*w.U*(2*w.U))

theorem prime_choices (hi : ∀ i ∈ O, i.Valid w) (hk : ∀ i ∈ O, i.key = o.key)
    (hp : Ways O Row.p H) : (O.card:ℝ) ≤ H*partnerPrice w := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  refine by_fibres hp (by unfold partnerPrice;positivity) ?_
  intro j hj S hs he
  exact partner_count (fun i hm => hi i (hs hm)) (hi j hj)
    (fun i hm => (hk i (hs hm)).trans (hk j hj).symm) he

theorem partner_total (hs : D₂ ⊆ twins w G R) (u : Row → ℝ)
    (hu : ∀ o ∈ part w G R, ∀ I : Finset Row,
      (∀ i ∈ I, (o,i) ∈ D₂) → (I.card:ℝ) ≤ u o) :
    (D₂.card:ℝ) ≤ ∑ o ∈ part w G R, u o := by
  have hh : ∀ z ∈ D₂, z.1 ∈ part w G R := fun _ hz => (mem_twins.mp (hs hz)).1
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) hh,Nat.cast_sum]
  refine sum_le_sum fun o ho => ?_
  let V := D₂.filter fun z => z.1 = o
  have he (z) (hz : z ∈ V) := (mem_filter.mp hz).2
  have ht : (V.image Prod.snd).card = V.card :=
    card_image_of_injOn fun x hx y hy he' => Prod.ext ((he x hx).trans (he y hy).symm) he'
  rw [← ht]
  refine hu o ho _ ?_
  intro i hi
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  rw [← he z hz,Prod.mk.eta]
  exact (mem_filter.mp hz).1

theorem obstruction_total (hs : D₂ ⊆ twins w G R)
    (he : ∀ z ∈ D₂, obstruct z.1 z.2) :
    (D₂.card:ℝ) ≤ (part w G R).card * (2*w.x*partnerPrice w) := by
  rw [← nsmul_eq_mul,← sum_const]
  refine partner_total hs _ ?_
  intro o ho I hI
  have hm (i) (hi : i ∈ I) := mem_twins.mp (hs (hI i hi))
  have hi (i) (h : i ∈ I) := (mem_part.mp (hm i h).2.1).1
  exact prime_choices hi (o := o) (fun i h => (hm i h).2.2.symm)
    (obstruction_ways (mem_part.mp ho).1 hi (fun i h => he _ (hI i h)))

theorem obstruction_swap (hs : D₂ ⊆ twins w G R)
    (he : ∀ z ∈ D₂, obstruct z.2 z.1) :
    (D₂.card:ℝ) ≤ (part w G R).card * (2*w.x*partnerPrice w) := by
  rw [← card_image_of_injective D₂ (Prod.swap_injective (α := Row) (β := Row))]
  refine obstruction_total ?_ ?_
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨h₁,h₂,h₃⟩ := mem_twins.mp (hs hi)
    exact mem_twins.mpr ⟨h₂,h₁,h₃.symm⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  exact he i hi

theorem vanishing_total (h₀ : Band w G R J) (hs : D₂ ⊆ twins w G R)
    (he : ∀ z ∈ D₂, firstMinor z.1 z.2 = 0)
    (hp : ∀ z ∈ D₂, z.2.p ≠ z.1.p) :
    (D₂.card:ℝ) ≤ 384*w.L/R*partnerPrice w * firstPrice w (2*R) := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hh (i) (hi : i ∈ part w G R) := mem_part.mp hi
  have hu := first_count (fun i hi => (hh i hi).1) (by positivity : 0 ≤ 2*R)
    fun i hi => (hh i hi).2.2.2.2.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by unfold partnerPrice;positivity :
    0 ≤ 384*w.L/R*partnerPrice w))
  rw [mul_sum]
  refine partner_total hs _ ?_
  intro o ho I hI
  have hm (i) (hi : i ∈ I) := mem_twins.mp (hs (hI i hi))
  have hi (i) (h : i ∈ I) := (mem_part.mp (hm i h).2.1).1
  have hk (i) (h : i ∈ I) : i.key = o.key := (hm i h).2.2.symm
  have ht := vanishing_ways (hh o ho).1 hi hk (fun i h => he _ (hI i h))
    (fun i h => hp _ (hI i h)) (hh o ho).2.2.2.1 hR
  exact (prime_choices hi hk ht).trans_eq (by ring)

end
end
end Collisions.Bilinear
