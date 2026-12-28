module

public import MixedCube.EnvelopeBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # All pieces with a given rational product inherit the chosen marks -/

namespace Collisions.Labels
open Finset Complements Graph Pairs
open scoped Classical

@[expose] public section
noncomputable section

variable {M N R T b : ℝ} {S : Finset ℤ} {E F : Finset Edge} {p d : ℕ}
  {f g : ℤ → ℝ} {Q : Edge → ℕ} {i w : ℚ} {e : Edge}


structure Stage (M N R T b : ℝ) (f g : ℤ → ℝ) (E : Finset Edge)
    (Q : Edge → ℕ) (S : Finset ℤ) (p : ℕ) : Prop extends OpenData M N R T b f g E Q where
  limits : Limits M N R T p
  box : Box M S
  grid : Grid S p g
  right : ∀ e ∈ E, e.2 ∈ S

def product (E : Finset Edge) (Q : Edge → ℕ) (b : ℝ) (e : Edge) := value Q b (key E e)

def discard (U : Finset Edge) (u : Edge → ℚ) (w : ℚ) := U.filter fun e => u e ≠ w

namespace Stage
variable (h : Stage M N R T b f g E Q S p)
include h

theorem admissible (he : e ∈ chosen M R T E) :
    ((product E Q b e).den:ℝ) ≤ caps R T ∧ Fit N (allowance R T) b (product E Q b e) :=
  h.toOpenData.amount he

theorem sub_moment (hs : F ⊆ chosen M R T E) {V : ℝ}
    (hv : ((equalPairs S g).card:ℝ) ≤ V ∨ caps R T ≤ M ∧ M^2/i.den ≤ V) :
    moment M (piece F (product E Q b) i) ≤
      T^13*envelope M N (caps R T) (allowance R T) p i.den V := by
  have he : piece F (product E Q b) i ⊆ E :=
    (filter_subset _ _).trans (hs.trans chosen_edges)
  refine fixed_fraction h.limits (h.geo.sub he) h.box h.grid (fun e he' => h.right e (he he'))
    (b := b) (f := f) (x := fraction Q f g E) ?_ hv
  intro e he'
  obtain ⟨hl,hu⟩ := mem_filter.mp he'
  rw [← hu]
  exact h.toOpenData.marked (hs hl)

theorem sparse_rows (hs : F ⊆ chosen M R T E) :
    ((F.image (rowValue (product E Q b))).card:ℝ) ≤ 1200000*M*R := by
  have he : F.image (rowValue (product E Q b)) ⊆
      (containers M R).image (fun k => (k.1,value Q b k)) := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨key E e,h.toOpenData.belongs (hs he),rfl⟩
  exact (Nat.cast_le.mpr ((card_le_card he).trans card_image_le)).trans
    (container_size h.scale.m1 h.scale.rp)

theorem large_moment (hs : F ⊆ chosen M R T E) (hl : T^64*R^9 ≤ M)
    (hi : i ∈ F.image (product E Q b)) :
    moment M (piece F (product E Q b) i) ≤ T^13*(4*M^3)*(1/i.den) := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  have ht := h.scale.tp
  refine (h.sub_moment hs (Or.inr ⟨caps_fit h.scale hl,le_rfl⟩)).trans ?_
  exact (mul_le_mul_of_nonneg_left (large_envelope h.scale h.limits (Rat.den_pos _)
    (h.admissible (hs he)).1 hl) (by positivity)).trans_eq (by ring)

end Stage

end
end
end Collisions.Labels
