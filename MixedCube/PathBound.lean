module

public import MixedCube.GroupExtension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The endpoint and the main term for one pair of right vertices -/

namespace Collisions.Pairs
open Finset Graph
open scoped Classical

@[expose] public section
noncomputable section

namespace Sheet

variable {d : ℕ} (C : Sheet d) {r r' s t : ℤ} {θ φ : ℚ}

def factor := 50000*C.T*C.M/((C.p:ℝ)*C.P)

theorem factor_nonneg : 0 ≤ C.factor := by
  have := C.tp; have := C.mp; unfold factor; positivity

variable [NeZero d]

theorem one_group {z : Label d} (hz : z ∈ C.groups s t) :
    ((C.centres s t z).card:ℝ) ≤ C.T^2*
      (1+C.factor*(band C.p (C.offset s t z.1)/idx C.P z.1)) := by
  refine (C.centres_count hz).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ?_) (sq_nonneg _))
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  change 129*C.M/C.I s t/((idx C.P (C.angle s t i):ℝ)*C.P) ≤
    C.factor*(band C.p (C.offset s t (C.angle s t i))/idx C.P (C.angle s t i))
  have hk := idx_pos C.P (C.angle s t i)
  have ht := C.tp; have hp := C.pp; have hm := C.mp; have hi' := C.ip s t;have hP := C.prec
  have he := C.kernel hi
  unfold factor
  field_simp at he ⊢
  linarith [show 0 ≤ C.T*band C.p (C.offset s t (C.angle s t i))*C.I s t from
    mul_nonneg (mul_nonneg ht.le (band_nonneg ..)) hi'.le]

theorem paths_bound (s t : ℤ) :
    ((C.paths s t).card:ℝ) ≤ C.T^2*(((C.groups s t).card:ℝ)+C.factor*C.localCost s t) := by
  have ht : Set.MapsTo (C.key s t) (C.paths s t) (C.groups s t) :=
    fun r hr => mem_image_of_mem _ hr
  rw [card_eq_sum_card_fiberwise ht,Nat.cast_sum]
  refine (sum_le_sum (fun z hz => C.one_group hz)).trans ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (C.sum_kernel s t) C.factor_nonneg)) (sq_nonneg _)

omit [NeZero d] in
theorem groups_empty (h : ¬ (C.D:ℤ) ∣ t-s) : C.groups s t = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
  obtain ⟨r,hr,_⟩ := mem_image.mp hz
  exact h (C.classes hr).1

end Sheet

end
end
end Collisions.Pairs
