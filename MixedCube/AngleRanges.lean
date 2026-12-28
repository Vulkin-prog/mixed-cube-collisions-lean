module

public import MixedCube.AngleLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A diameter bound in each fibre and a simultaneous lower bound for the kernel -/

namespace Collisions.Pairs
open Finset Graph
open scoped Classical

@[expose] public section
noncomputable section

namespace Sheet

variable {d : ℕ} (C : Sheet d) {r r' s t : ℤ} {θ φ : ℚ}

theorem span (hr : r ∈ C.paths s t) (hr' : r' ∈ C.paths s t)
    (ht : C.angle s t r = C.angle s t r') :
    (r:ℝ)-r' ≤ 129*C.M/C.I s t := by
  obtain ⟨h1,h2⟩ := C.mem_paths.mp hr
  obtain ⟨h3,h4⟩ := C.mem_paths.mp hr'
  have hm := C.mp
  have hn := C.np
  have h5 (i : ℤ) (hi : (i,s) ∈ C.E) :
      C.M < ((t-i:ℤ):ℝ)-((t-s:ℤ):ℝ) ∧ ((t-i:ℤ):ℝ)-((t-s:ℤ):ℝ) ≤ 2*C.M := by
    rw [← Int.cast_sub,sub_sub_sub_cancel_left]; exact C.sizes hi
  have he := C.angle_scaled hr
  rw [ht] at he
  have hh := reciprocal_gap hm (C.sizes h4) (C.sizes h2) (h5 _ h3) (h5 _ h1)
    (C.angle_scaled hr') he
  push_cast at hh
  rw [sub_sub_sub_cancel_left] at hh
  have hd : (r:ℝ)-r' ≤ C.M := by
    have hu := C.sizes h1;have hv := C.sizes h3
    rw [Int.cast_sub] at hu hv
    linarith
  rw [le_div_iff₀ (C.ip ..),I]
  field_simp at hh ⊢
  linarith [mul_le_mul_of_nonneg_right hd hm.le]

theorem tight (hr : r ∈ C.paths s t) : |C.offset s t (C.angle s t r)| < 1/4 := by
  have hj : C.J ≤ C.B := by
    have hh : (1:ℝ) ≤ (C.x (r,s)).den := by exact_mod_cast (C.x (r,s)).den_pos
    exact (le_mul_of_one_le_left (zero_le_one.trans C.j1) hh).trans
      (C.bound _ (C.mem_paths.mp hr).1)
  refine (C.angle_close hr).trans_lt ((div_lt_iff₀ C.xp).mpr ?_)
  unfold X
  linarith [C.par.small,C.index_le hr]

theorem kernel (hr : r ∈ C.paths s t) :
    (C.p:ℝ)/C.I s t ≤ 384*C.T*band C.p (C.offset s t (C.angle s t r)) := by
  have ht := C.tp
  have hi := C.ip s t
  have hp := C.pp
  have hx := C.xp
  have h1 : 1 ≤ 48*C.T*C.I s t :=
    one_le_mul_of_one_le_of_one_le (by linarith [C.par.budget.one]) (C.i1 s t)
  have he : 6*((C.p:ℝ)/(48*C.T*C.I s t))*|C.offset s t (C.angle s t r)| ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (C.angle_close hr) (by positivity)).trans ?_
    have hm := C.mp;have hn := C.np
    field_simp
    linarith [C.par.upper]
  have hh := band_near C.par.pos (div_le_self hp.le h1) he
  field_simp at hh ⊢
  linarith

theorem near_injective {z z' : ℝ} (hz : |z| < 1/4) (hz' : |z'| < 1/4)
    {j : ℤ} (he : z-z' = j) : z = z' := by
  have h : j = 0 := by
    apply Graph.tiny_integer
    rw [← he]
    exact (abs_sub ..).trans_lt (by linarith)
  rw [h,Int.cast_zero] at he
  exact sub_eq_zero.mp he

end Sheet

end
end
end Collisions.Pairs
