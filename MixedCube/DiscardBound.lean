module

public import MixedCube.BudgetBins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Two sparsity estimates for the discarded fractions -/

namespace Collisions.Labels
open Finset Complements Graph Pairs
open scoped Classical

@[expose] public section
noncomputable section

variable {X N B b T M R : ℝ} {w : ℚ} {S : Finset ℚ} {E : Finset Edge}

theorem discarded_sum (h : Budget X T) (hn : 0 < N) (hb : 0 < B) (hw : Fit N B b w)
    (hu : ∀ i ∈ S, Fit N B b i ∧ w.den ≤ i.den ∧ i ≠ w ∧ (i.den:ℝ) ≤ X) :
    ∑ i ∈ S, 1/(i.den:ℝ) ≤ T*(12*B/N) := by
  have he (i : ℚ) (hi : i ∈ S) := bin_mem h (hu i hi).2.2.2
  rw [← sum_fiberwise_of_maps_to he]
  suffices hh : ∀ j ∈ range ⌊T⌋₊,
      ∑ i ∈ S with bin i = j, 1/(i.den:ℝ) ≤ 12*B/N by
    refine (sum_le_sum hh).trans ?_
    rw [sum_const,nsmul_eq_mul,card_range]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le h.pos.le) (by positivity)
  intro j _
  let U := S.filter fun i => bin i = j
  have hc : (U.card:ℝ) ≤ 12*B*2^j/N := by
    refine bin_size hn hb hw fun i hi => ?_
    obtain ⟨hi,hj⟩ := mem_filter.mp hi
    obtain ⟨h1,h2,h3,_⟩ := hu i hi
    exact ⟨h1,h2,h3,hj⟩
  have hh (i : ℚ) (hi : i ∈ U) : 1/(i.den:ℝ) ≤ 1/(2:ℝ)^j := by
    rw [← (mem_filter.mp hi).2]
    exact one_div_le_one_div_of_le (by positivity) (dyad i).1
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by field_simp)

def rowValue (u : Edge → ℚ) (e : Edge) := (e.1,u e)

theorem sparse_cauchy (geo : Geometry M E) (u : Edge → ℚ) :
    (E.card:ℝ)^2 ≤ (E.image (rowValue u)).card*
      ∑ i ∈ E.image u, moment M (piece E u i) := by
  let L := E.image (rowValue u)
  let a (z : ℤ × ℚ) := deg (piece E u z.2) z.1
  have he : (E.card:ℝ) = ∑ z ∈ L, a z := by
    rw [card_eq_sum_card_fiberwise (f := rowValue u) (t := L)
      (fun _ hi => mem_image_of_mem _ hi),Nat.cast_sum]
    refine sum_congr rfl fun z _ => ?_
    simp only [a,deg,piece,filter_filter,rowValue,Prod.ext_iff,and_comm]
  have hl : L ⊆ Plane.axis (4*M) ×ˢ E.image u := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨Plane.mem_axis.mpr (geo.left _ he),mem_image_of_mem _ he⟩
  rw [he]
  refine (cauchy L a).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine le_trans (sum_le_sum_of_subset_of_nonneg hl (fun _ _ _ => sq_nonneg _)) ?_
  rw [sum_product,sum_comm]
  exact le_rfl

theorem container_size (hm : 1 ≤ M) (hr : 0 < R) :
    ((containers M R).card:ℝ) ≤ 1200000*M*R := by
  have hm' := zero_lt_one.trans_le hm
  rw [containers,card_product,Nat.cast_mul]
  exact (mul_le_mul (Geometry.axis_bound hm) (lengths_card (by positivity))
    (by positivity) (by positivity)).trans_eq (by ring)

end
end
end Collisions.Labels
