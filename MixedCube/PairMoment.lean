module

public import MixedCube.DegreePartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Lemma 3.1 with explicit divisor and grid losses -/

namespace Collisions.Pairs
open Finset Graph
open scoped Classical

@[expose] public section
noncomputable section

variable {M N A B T V b : ℝ} {S : Finset ℤ} {E : Finset Edge} {p : ℕ}
  {f g : ℤ → ℝ} {i : ℚ} {x : Edge → ℚ}


/-- The selected graph may be thinned arbitrarily. Each edge must be
marked by the same product fraction i. The two alternatives give,
respectively, energy and the reciprocal denominator. -/
theorem fixed_fraction (h : Parameters M N A B T p) (geo : Geometry M E) (box : Box M S)
    (hg : Grid S p g) (hs : ∀ e ∈ E, e.2 ∈ S)
    (marks : ∀ e ∈ E, Mark M N A B b f g e i (x e))
    (hv : ((equalPairs S g).card:ℝ) ≤ V ∨ A ≤ M ∧ M^2/i.den ≤ V) :
    moment M E ≤ T^13*envelope M N A B p i.den V := by
  let : NeZero i.den := ⟨i.den_pos.ne'⟩
  have ht := h.budget.pos
  have hz : 0 ≤ envelope M N A B p i.den V :=
    Alternative.major_nonneg (zero_le_one.trans h.m) (zero_le_one.trans h.n)
      (zero_le_one.trans h.a) (zero_le_one.trans h.b) hv
  by_cases hn : E.Nonempty
  · have hh (e : Edge) (he : e ∈ E) := get_coord (marks e he).product
    choose! D k a hD hc using hh
    have hl (e : Edge) (he : e ∈ E) :
        0 < D e ∧ ((i.den*D e:ℕ):ℝ) ≤ A := by
      have ha := hc e he
      have hd : i.den*D e ∣ (x e).den := by rw [ha.den];exact dvd_mul_right ..
      exact ⟨Nat.pos_of_dvd_of_pos ((dvd_mul_left _ _).trans hd) (x e).den_pos,
        (Nat.cast_le.mpr (Nat.le_of_dvd (x e).den_pos hd)).trans (marks e he).den⟩
    obtain ⟨e,he⟩ := hn
    have hi : (i.den:ℝ) ≤ M*N :=
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (hl _ he).1)).trans
        ((hl _ he).2.trans h.ax)
    have hcard : ((E.image D).card:ℝ) ≤ T^2 := by
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h.layers i.den i.den_pos hi)
      intro v hv
      obtain ⟨e',he',rfl⟩ := mem_image.mp hv
      exact mem_layers.mpr ⟨(hl _ he').1,(Nat.cast_le.mpr
        (Nat.le_mul_of_pos_left _ i.den_pos)).trans ((hl _ he').2.trans h.ax),hD _ he'⟩
    have hb (v : ℕ) (hv' : v ∈ E.image D) :
        moment M (piece E D v) ≤ T^9*envelope M N A B p i.den V := by
      obtain ⟨e',he',rfl⟩ := mem_image.mp hv'
      have hl' := hl _ he'
      let C : Sheet i.den := {
        M, N, A, B, T, p, D := D e', c := i.num, β := b-i, f, g, S
        E := piece E D (D e'), x, k, a
        par := h, pos := hl'.1, lim := hl'.2, smooth := hD _ he', cop := i.reduced
        geo := geo.sub (filter_subset _ _)
        right := fun e he => hs e (mem_filter.mp he).1
        box, grid := hg
        coord := fun e he => (mem_filter.mp he).2 ▸ hc e (mem_filter.mp he).1
        den := fun e he => (marks e (mem_filter.mp he).1).den
        bound := fun e he => (marks e (mem_filter.mp he).1).budget
        lift := fun e he => (marks e (mem_filter.mp he).1).lift }
      have hA : Alternative M S g i.den (D e') V :=
        hv.imp_right fun hb => ⟨hl'.2.trans hb.1,hb.2⟩
      exact C.layer_bound hA
    exact (partition_moment M E D hb).trans ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hcard 2) (by positivity)).trans_eq (by ring))
  · rw [not_nonempty_iff_eq_empty.mp hn]
    simpa [moment,deg] using (show 0 ≤ T^13*envelope M N A B p i.den V by positivity)

end
end
end Collisions.Pairs
