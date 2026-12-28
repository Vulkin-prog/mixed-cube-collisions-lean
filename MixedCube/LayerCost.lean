module

public import MixedCube.EndpointCost
public import MixedCube.DegreeSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Summation over endpoint pairs, with the diagonal restored -/

namespace Collisions.Pairs
open Finset Graph Complements
open scoped Classical

@[expose] public section
noncomputable section

namespace Sheet

variable {d : ℕ} (C : Sheet d) {r r' s t : ℤ} {θ φ : ℚ}

theorem edge_count : (C.E.card:ℝ) ≤ 144*C.M^2 := by
  have he : C.E ⊆ Plane.axis (4*C.M) ×ˢ C.S :=
    fun e he => mem_product.mpr ⟨Plane.mem_axis.mpr (C.geo.left e he),C.right e he⟩
  have hm := C.mp
  refine (Nat.cast_le.mpr (card_le_card he)).trans ?_
  rw [card_product,Nat.cast_mul]
  exact (mul_le_mul (Geometry.axis_bound C.par.m) C.box.card (by positivity)
    (by positivity)).trans_eq (by ring)

variable [NeZero d]

theorem layer_cost :
    moment C.M C.E ≤ 144*C.M^2+2*(C.T^2*
      (192*C.T^2*C.M^2*Real.sqrt d*C.breadth+
        C.factor*cost d C.S C.g C.c C.p C.D C.K)) := by
  rw [C.paths_split,← C.local_sum]
  refine add_le_add C.edge_count (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  calc
    _ ≤ ∑ s ∈ C.S, ∑ t ∈ C.above s, C.T^2*(((C.groups s t).card:ℝ)+
        C.factor*C.localCost s t) :=
      sum_le_sum fun s _ => sum_le_sum fun t _ => C.paths_bound s t
    _ ≤ _ := by
      simp only [← mul_sum,sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (add_le_add C.all_groups
        (mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => ?_) C.factor_nonneg)) (sq_nonneg _)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ => C.local_nonneg s t

theorem k_le : (C.K:ℝ) ≤ C.A^2/(d:ℝ)^2 := by
  have hd := NeZero.pos d
  refine (Nat.floor_le (by positivity : 0 ≤ C.A^2/(C.P:ℝ)^2)).trans ?_
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (pow_le_pow_left₀ (by positivity) C.dl _)

theorem main_bound {V : ℝ} (hv : Alternative C.M C.S C.g d C.D V) :
    C.factor*cost d C.S C.g C.c C.p C.D C.K ≤
      30000000*C.T^6*(C.M*V+C.M^3*C.A^2/(C.p*(d:ℝ)^2)) := by
  have hm := C.mp;have hp := C.pp;have ht := C.tp;have hd := NeZero.pos d;have hu := C.pos
  have he := C.data.cost_bound C.box C.grid hv C.K
  have hh := add_le_add (mul_le_mul_of_nonneg_right C.k_le (sq_nonneg C.M))
      (le_refl ((C.p:ℝ)*V))
  refine (mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul_of_nonneg_left hh (by positivity))) C.factor_nonneg).trans_eq ?_
  unfold factor P
  push_cast; field_simp; ring

theorem breadth_le :
    C.breadth ≤ 1+16*C.B*C.A^3/((d:ℝ)^3*C.X) := by
  have ha := C.ap;have hb := C.bp;have hx := C.xp;have hd := NeZero.pos d
  apply add_le_add le_rfl
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) C.dl _) hx.le)

end Sheet

end
end
end Collisions.Pairs
