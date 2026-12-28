module

public import MixedCube.GridLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Rounding only the side where a cover is sought -/

namespace Collisions.Labels
open Finset Complements Graph Pairs Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {M N R T b : ℝ} {S : Finset ℤ} {E F : Finset Edge} {p d : ℕ}
  {f g : ℤ → ℝ} {Q : Edge → ℕ} {i w : ℚ} {e : Edge}

variable {X ε δ γ ρ L : ℝ} {a : ℝ} {W : Finset ℝ}


/-- Centres of closed arcs of length 1/X on the circle. -/
def Covered (X : ℝ) (W : Finset ℝ) (x : ℝ) := ∃ y ∈ W, Near (x-y) (1/(2*X))

def cells (X : ℝ) (g : ℤ → ℝ) (s : ℤ) := (round ((⌈X⌉₊:ℝ)*g s):ℝ)/⌈X⌉₊

def ApproxGraph (N b : ℝ) (f g : ℤ → ℝ) (E : Finset Edge) :=
  ∀ e ∈ E, Near (((e.2:ℝ)-e.1)*(g e.2-f e.1)-b) (3/N)

theorem ceil_grid (hx : 1 ≤ X) : Comparable X 2 ⌈X⌉₊ :=
  ⟨by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hx)],by linarith [Nat.le_ceil X]⟩

theorem cell_grid (hx : 0 < X) : Grid S ⌈X⌉₊ (cells X g) := by
  intro s _
  have := Nat.ceil_pos.mpr hx
  exact ⟨round ((⌈X⌉₊:ℝ)*g s),by unfold cells;field_simp⟩

theorem cell_close (hx : 0 < X) (s : ℤ) (g : ℤ → ℝ) :
    |g s-cells X g s| ≤ 1/(2*X) := by
  have hp := Nat.ceil_pos.mpr hx
  have hu := abs_sub_round ((⌈X⌉₊:ℝ)*g s)
  refine le_trans ?_ (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (Nat.le_ceil X) (by norm_num)))
  have hh : g s-cells X g s =
      ((⌈X⌉₊:ℝ)*g s-round ((⌈X⌉₊:ℝ)*g s))/⌈X⌉₊ := by unfold cells; field_simp
  rw [hh,abs_div,abs_of_pos (by positivity : 0 < (⌈X⌉₊:ℝ))]
  exact (div_le_div_of_nonneg_right hu (Nat.cast_nonneg _)).trans_eq (by ring)

theorem cell_covers (hx : 0 < X) {s : ℤ} (hs : Int.fract (cells X g s) ∈ W) :
    Covered X W (g s) := by
  refine ⟨_,hs,⌊cells X g s⌋,?_⟩
  rw [sub_sub,Int.fract_add_floor]
  exact cell_close hx _ _

theorem rounded_test (hm : 0 < M) (hn : 0 < N) (hx : X = M*N)
    (geo : Geometry M E) (h : ApproxGraph N b f g E) :
    TestEdges N b f (cells X g) E := by
  intro e he
  have hl := geo.size e he
  have h0 := hx.symm ▸ mul_pos hm hn
  have hh : |((e.2:ℝ)-e.1)*(g e.2-cells X g e.2)| ≤ 1/N := by
    rw [abs_mul,abs_of_pos (hm.trans hl.1)]
    refine (mul_le_mul hl.2 (cell_close h0 e.2 g) (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [hx];field_simp
  exact ((h e he).sub (Near.abs hh)).change (by ring) (by exact le_of_eq (by ring))

end
end
end Collisions.Labels
