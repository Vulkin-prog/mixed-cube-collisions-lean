module

public import MixedCube.ArcFrame
public import MixedCube.ArcSeparated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A lower bound for edges missed on the right alone -/

namespace Collisions.Packing
open Finset Real Filter Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

namespace Layout
variable {w : Layout} {p : Ticket} {X : ℝ} {e : ℤ × ℤ} {o : ℤ}

theorem constraint (he : e ∈ w.edges o) :
    Near (((e.2:ℝ)-e.1)*(w.g o e.2-w.f o e.1)) 0 := by
  rcases mem_union.mp he with h|h
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    rw [sparse,eval_shift,eval_f,eval_g]
    exact exact_edge hp
  · obtain ⟨v,_,rfl⟩ := mem_image.mp h
    simp only [thick,eval_g,eval_f,front,back,ite_eq_right (not_lt.mpr (Nat.le_add_right _ _)),
      sub_self,mul_zero]
    exact Near.abs (by norm_num)

def missed (w : Layout) (o : ℤ) (X : ℝ) (R : Finset ℝ) :=
  (w.edges o).filter fun e => ¬ ∃ z ∈ R, Near (w.g o e.2-z) (1/(2*X))

theorem missed_count (w : Layout) (o : ℤ) (X : ℝ) (R : Finset ℝ) :
    (w.tickets.filter fun p => ¬w.hit X R p).card ≤ (w.missed o X R).card := by
  refine card_le_card_of_injOn (w.sparse o) ?_ ?_
  · intro p hp
    obtain ⟨hm,hc⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem _ hm),?_⟩
    rw [sparse,eval_g]
    exact hc
  · exact (w.inject o).mono (filter_subset _ _)

/-- The extra quarter of a block in the normalized count matters
at the endpoint. Restricting only full blocks would give equality. -/
theorem obstruction (hx : (w.denom:ℝ) < X) (o : ℤ) (R : Finset ℝ) :
    (4*(w.n:ℝ)+1)*w.t^3*w.B^2 ≤
      (R.card:ℝ)*(4*w.t*w.B^2)+(w.missed o X R).card := by
  have hc := Nat.add_le_add (hit_count hx R) (missed_count w o X R)
  rw [card_filter_add_card_filter_not,ticket_count] at hc
  exact_mod_cast hc

def M (w : Layout) : ℝ := 2*w.H

theorem size (w : Layout) : w.M = 4*(w.t:ℝ)^2*w.B := by
  unfold M H
  push_cast
  ring

theorem unit (w : Layout) : 1 ≤ w.M := by
  have h : (1:ℝ) ≤ w.H := by exact_mod_cast w.pos
  unfold M
  linarith

theorem density (w : Layout) (o : ℤ) {ρ : ℝ} (hr : ρ ≤ 1/16) :
    ρ*w.M^2 ≤ (w.edges o).card := by
  refine le_trans (mul_le_mul_of_nonneg_right hr (sq_nonneg _)) ?_
  have h : (w.half:ℝ)^2 ≤ (w.edges o).card := by exact_mod_cast w.count_lower o
  rw [M,twice]
  push_cast
  linarith

/-- At the endpoint each arc costs at most 4tB² edges. There are
49t³B² sparse edges and the allowed number of exceptions is 32t³B². -/
theorem endpoint_bound (hn : w.n = 12) (hx : (w.denom:ℝ) < X) (o : ℤ)
    (R : Finset ℝ) (hr : (R.card:ℝ) ≤ 4*(w.t:ℝ)^2) :
    33*(w.t:ℝ)^3*w.B^2 ≤ (w.missed o X R).card := by
  have h := obstruction hx o R
  rw [hn] at h
  have h1 := mul_le_mul_of_nonneg_right hr (show (0:ℝ) ≤ 4*w.t*w.B^2 by positivity)
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,h1]

end Layout

end
end
end Collisions.Packing
