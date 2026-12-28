module

public import MixedCube.PathBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The total endpoint cost over all positive differences -/

namespace Collisions.Pairs
open Finset Graph
open scoped Classical

@[expose] public section
noncomputable section

namespace Sheet

variable {d : ℕ} (C : Sheet d) {r r' s t : ℤ} {θ φ : ℚ}

def above (s : ℤ) := C.S.filter fun t => s < t
def hits (s : ℤ) := (C.above s).filter fun t => (C.D:ℤ) ∣ t-s

theorem hits_count (s : ℤ) :
    ∑ t ∈ C.above s, ((C.groups s t).card:ℝ) =
    ∑ t ∈ C.hits s, ((C.groups s t).card:ℝ) := by
  refine (sum_subset (filter_subset _ _) ?_).symm
  intro t ht hn
  have hh : ¬ (C.D:ℤ) ∣ t-s := fun h => hn (mem_filter.mpr ⟨ht,h⟩)
  simp [C.groups_empty hh]

variable [NeZero d]

theorem hits_weight (hs : s ∈ C.S) :
    ∑ t ∈ C.hits s, C.weight s t ≤ C.T*(8*C.M) := by
  let v (t : ℤ) := (t-s)/C.D
  have hm := C.mp
  have hd : (1:ℝ) ≤ C.D := by exact_mod_cast C.pos
  have he (t : ℤ) (ht : t ∈ C.hits s) : v t*C.D = t-s :=
    Int.ediv_mul_cancel (mem_filter.mp ht).2
  have hw (t : ℤ) (ht : t ∈ C.hits s) : v t ∈ lengths (8*C.M) := by
    obtain ⟨h1,h2⟩ := mem_filter.mp (mem_filter.mp ht).1
    have hu : 0 < v t := pos_of_mul_pos_left (by rw [he t ht];exact sub_pos.mpr h2)
      (Int.natCast_nonneg C.D)
    have hh : (v t:ℝ)*C.D = t-(s:ℝ) := by exact_mod_cast he t ht
    exact mem_lengths.mpr ⟨hu,(le_mul_of_one_le_right (by positivity) hd).trans
      (hh.trans_le ((le_abs_self _).trans (C.box.distance h1 hs)))⟩
  refine le_trans ?_ ((sum_gcd (NeZero.pos d) (by positivity : 0 ≤ 8*C.M)).trans
    (mul_le_mul_of_nonneg_right C.tau (by positivity)))
  refine sum_le_sum_of_injOn v ?_ (image_subset_iff.mpr hw) (fun _ _ => le_rfl)
    (fun _ _ _ => by positivity)
  intro x hx y hy h
  have hh : x-s = y-s := by rw [← he x hx,← he y hy,h]
  omega

theorem sum_groups (hs : s ∈ C.S) :
    ∑ t ∈ C.above s, ((C.groups s t).card:ℝ) ≤
      C.breadth*(C.T*(2*Real.sqrt d*(C.T*(8*C.M)))) := by
  rw [C.hits_count s]
  refine (sum_le_sum (fun t _ => C.groups_count s t)).trans ?_
  rw [← mul_sum,← mul_sum,← mul_sum]
  have := C.tp;have := C.breadth_pos
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (C.hits_weight hs) (by positivity)) (by positivity)) (by positivity)

theorem all_groups :
    ∑ s ∈ C.S, ∑ t ∈ C.above s, ((C.groups s t).card:ℝ) ≤
      192*C.T^2*C.M^2*Real.sqrt d*C.breadth := by
  refine (sum_le_sum (fun _ hs => C.sum_groups hs)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have := C.tp; have := C.breadth_pos; have := C.mp
  exact (mul_le_mul_of_nonneg_right C.box.card (by positivity)).trans_eq (by ring)

end Sheet

end
end
end Collisions.Pairs
