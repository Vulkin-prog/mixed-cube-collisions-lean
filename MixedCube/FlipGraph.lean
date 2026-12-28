module

public import MixedCube.PopularCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Signed reflection and exchange of the two label sets -/

namespace Collisions.Labels
open Finset Complements Graph Pairs Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {M N R T b : ℝ} {S : Finset ℤ} {E F : Finset Edge} {p d : ℕ}
  {f g : ℤ → ℝ} {Q : Edge → ℕ} {i w : ℚ} {e : Edge}

variable {X ε δ γ ρ L : ℝ} {a : ℝ} {W : Finset ℝ}


def flipEdge (e : Edge) : Edge := (-e.2,-e.1)
def flipLabel (f : ℤ → ℝ) (r : ℤ) := -f (-r)

theorem flip_injective : Function.Injective flipEdge :=
  (show Function.Involutive flipEdge from fun e => by simp [flipEdge]).injective

theorem flip_geometry (h : Geometry M E) : Geometry M (E.image flipEdge) := by
  constructor <;> intro i hi <;> obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  · simpa only [flipEdge,Int.cast_neg,abs_neg] using h.right e he
  · simpa only [flipEdge,Int.cast_neg,abs_neg] using h.left e he
  · simpa only [flipEdge,Int.cast_neg,neg_sub_neg] using h.size e he

theorem flip_test (h : ApproxGraph N b f g E) :
    ApproxGraph N b (flipLabel g) (flipLabel f) (E.image flipEdge) := by
  intro i hi
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  simpa only [flipLabel,flipEdge,neg_neg,Int.cast_neg,neg_sub_neg] using h e he

theorem flip_arc (h : Covered X W (-a)) : Covered X (W.image Neg.neg) a := by
  obtain ⟨y,hy,hh⟩ := h
  exact ⟨-y,mem_image_of_mem _ hy,hh.neg.change (by ring) le_rfl⟩

theorem flip_card (E : Finset Edge) (X : ℝ) (f : ℤ → ℝ) (W : Finset ℝ) :
    (E.filter fun e => ¬ Covered X (W.image Neg.neg) (f e.1)).card ≤
    ((E.image flipEdge).filter fun e => ¬ Covered X W (flipLabel f e.2)).card := by
  refine card_le_card_of_injOn flipEdge ?_ flip_injective.injOn
  intro e he
  obtain ⟨h1,h2⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨mem_image_of_mem _ h1,fun hh => h2 (flip_arc ?_)⟩
  simpa only [flipEdge,flipLabel,neg_neg] using hh

end
end
end Collisions.Labels
