module

public import MixedCube.LayerMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Cauchy inequalities for a partition of the graph -/

namespace Collisions.Pairs
open Finset Complements Graph
open scoped Classical

@[expose] public section
noncomputable section

variable {M N A B T V b : ℝ} {S : Finset ℤ} {E : Finset Edge} {p : ℕ}
  {f g : ℤ → ℝ} {i : ℚ} {x : Edge → ℚ}


theorem cauchy {ι : Type*} (U : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ U, f i)^2 ≤ U.card*∑ i ∈ U, (f i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) f

theorem mass_moment (hm : 1 ≤ M) (h : Geometry M E) :
    (E.card:ℝ)^2 ≤ 12*M*moment M E := by
  rw [← deg_sum h]
  exact (cauchy ..).trans (mul_le_mul_of_nonneg_right (Geometry.axis_bound hm)
    (sum_nonneg fun _ _ => sq_nonneg _))

variable {ι : Type*} [DecidableEq ι]

def piece (E : Finset Edge) (u : Edge → ι) (v : ι) := E.filter fun e => u e = v

theorem deg_pieces (E : Finset Edge) (u : Edge → ι) (r : ℤ) :
    deg E r = ∑ v ∈ E.image u, deg (piece E u v) r := by
  have ht : Set.MapsTo u (↑(E.filter fun e => e.1 = r) : Set Edge) ↑(E.image u) :=
    fun e he => mem_image_of_mem u (mem_filter.mp he).1
  unfold deg piece
  rw [card_eq_sum_card_fiberwise ht,Nat.cast_sum]
  exact sum_congr rfl fun v _ => by rw [filter_filter,filter_filter];simp only [and_comm]

theorem partition_moment (M : ℝ) (E : Finset Edge) (u : Edge → ι)
    (h : ∀ v ∈ E.image u, moment M (piece E u v) ≤ V) :
    moment M E ≤ ((E.image u).card:ℝ)^2*V := by
  have hh (r : ℤ) (_hr : r ∈ Plane.axis (4*M)) :
      (deg E r)^2 ≤ (E.image u).card*∑ v ∈ E.image u, (deg (piece E u v) r)^2 := by
    rw [deg_pieces E u r]
    exact cauchy ..
  refine (sum_le_sum hh).trans ?_
  rw [← mul_sum,sum_comm]
  exact (mul_le_mul_of_nonneg_left (sum_le_sum h) (Nat.cast_nonneg _)).trans_eq (by simp; ring)

theorem Alternative.major_nonneg {d : ℕ} (hm : 0 ≤ M) (hn : 0 ≤ N) (ha : 0 ≤ A)
    (hb : 0 ≤ B) (hv : ((equalPairs S g).card:ℝ) ≤ V ∨ A ≤ M ∧ M^2/d ≤ V) :
    0 ≤ envelope M N A B p d V := by
  have hv' : 0 ≤ V := hv.elim (Nat.cast_nonneg _ |>.trans) fun h => (by positivity : 0 ≤ M^2/d).trans h.2
  unfold envelope; positivity

end
end
end Collisions.Pairs
