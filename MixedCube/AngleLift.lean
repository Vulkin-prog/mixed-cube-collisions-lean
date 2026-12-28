module

public import MixedCube.LayerGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The common interval for the differences of fractions -/

namespace Collisions.Pairs
open Finset Graph
open scoped Classical

@[expose] public section
noncomputable section

namespace Sheet

variable {d : ℕ} (C : Sheet d) {r r' s t : ℤ} {θ φ : ℚ}

def offset (s t : ℤ) (θ : ℚ) := C.g s-C.g t-(θ:ℝ)

theorem sizes (he : (r,s) ∈ C.E) :
    C.M < ((s-r:ℤ):ℝ) ∧ ((s-r:ℤ):ℝ) ≤ 2*C.M := by
  rw [Int.cast_sub]
  exact C.geo.size _ he

theorem positive (he : (r,s) ∈ C.E) : 0 < s-r := by
  exact_mod_cast C.mp.trans (C.sizes he).1

theorem short (hr : r ∈ C.paths s t) : |(t:ℝ)-s| ≤ C.M := by
  obtain ⟨hs,ht⟩ := C.mem_paths.mp hr
  have hh := C.sizes hs
  have hh' := C.sizes ht
  rw [Int.cast_sub] at hh hh'
  rw [abs_le]
  constructor <;> linarith

theorem index_le (hr : r ∈ C.paths s t) : C.I s t ≤ C.J := by
  unfold I J
  apply add_le_add le_rfl
  rw [abs_mul,div_le_iff₀ C.mp]
  have := C.np
  rw [mul_assoc]
  gcongr; exact C.short hr

theorem angled (hr : r ∈ C.paths s t) :
    |C.offset s t (C.angle s t r) -
      C.β*((t:ℝ)-s)/(((s-r:ℤ):ℝ)*((t-r:ℤ):ℝ))| ≤ 8/(C.M*C.N) := by
  obtain ⟨hs,ht⟩ := C.mem_paths.mp hr
  have hu := C.mp.trans (C.sizes hs).1
  have hv := C.mp.trans (C.sizes ht).1
  have he := (abs_sub ..).trans (add_le_add (C.lift _ hs) (C.lift _ ht))
  simp only [diff] at he
  rw [offset,angle,Rat.cast_sub]
  have hw : (t:ℝ)-s = ((t-r:ℤ):ℝ)-((s-r:ℤ):ℝ) := by push_cast; ring
  rw [hw]
  convert he using 2
  · field_simp; ring
  · ring

theorem angle_close (hr : r ∈ C.paths s t) :
    |C.offset s t (C.angle s t r)| ≤ 8*C.I s t/(C.M*C.N) := by
  obtain ⟨hs,ht⟩ := C.mem_paths.mp hr
  have hu := C.sizes hs
  have hv := C.sizes ht
  have hm := C.mp
  have hn := C.np
  have he := abs_add_le _ _ |>.trans (add_le_add (C.angled hr)
    (le_refl |C.β*((t:ℝ)-s)/(((s-r:ℤ):ℝ)*((t-r:ℤ):ℝ))|))
  rw [sub_add_cancel,abs_div,abs_of_pos (mul_pos (hm.trans hu.1) (hm.trans hv.1))] at he
  refine he.trans ((add_le_add le_rfl (div_le_div_of_nonneg_left (abs_nonneg _)
    (mul_pos hm hm) (mul_le_mul hu.1.le hv.1.le hm.le (hm.trans hu.1).le))).trans ?_)
  unfold I
  field_simp
  linarith [show 0 ≤ C.N*|C.β*((t:ℝ)-s)| by positivity]

theorem angle_scaled (hr : r ∈ C.paths s t) :
    |(((t-r:ℤ):ℝ)-((t-s:ℤ):ℝ))*C.offset s t (C.angle s t r) -
      C.β*((t:ℝ)-s)/((t-r:ℤ):ℝ)| ≤ 16/C.N := by
  obtain ⟨hs,ht⟩ := C.mem_paths.mp hr
  have hm := C.mp
  have hn := C.np
  have hu := C.sizes hs
  have hp := hm.trans hu.1
  have hw : ((t-r:ℤ):ℝ)-((t-s:ℤ):ℝ) = ((s-r:ℤ):ℝ) := by push_cast; ring
  have he := mul_le_mul hu.2 (C.angled hr) (abs_nonneg _) (by positivity)
  rw [← abs_of_pos hp,← abs_mul,mul_sub,← mul_div_assoc,abs_of_pos hp,mul_div_mul_left _ _ hp.ne'] at he
  rw [hw]
  exact he.trans_eq (by field_simp;ring)

end Sheet

end
end
end Collisions.Pairs
