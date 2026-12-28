module

public import MixedCube.AngleLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Spacing without a dyadic split in the residual denominator -/

namespace Collisions.Pairs
open Finset Graph
open scoped Classical

@[expose] public section
noncomputable section

namespace Sheet

variable {d : ℕ} (C : Sheet d) {r r' s t : ℤ} {θ φ : ℚ}

def breadth := 1+16*C.B*C.A^3/((C.P:ℝ)^3*C.X)

theorem index_prod (h : θ ∈ C.angles s t) :
    (C.P:ℝ)^2*idx C.P θ ≤ C.A^2 ∧
    C.J*(C.P:ℝ)^2*idx C.P θ ≤ C.B*C.A := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨hs,ht⟩ := C.mem_paths.mp hi
  have hx := C.coord _ hs
  have hy := C.coord _ ht
  have he : idx C.P (C.angle s t i) ≤ C.k (i,s)*C.k (i,t) :=
    Nat.le_of_dvd (mul_pos hx.pos hy.pos) ((idx_lcm hx hy).trans (Nat.lcm_dvd_mul ..))
  have hh : (C.P:ℝ)^2*idx C.P (C.angle s t i) ≤
      ((C.x (i,s)).den:ℝ)*(C.x (i,t)).den := by
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) (sq_nonneg _)).trans_eq ?_
    rw [hx.den,hy.den,P]
    push_cast; ring
  have ha := C.ap
  have hj := zero_le_one.trans C.j1
  constructor
  · rw [sq C.A]
    exact hh.trans (mul_le_mul (C.den _ hs) (C.den _ ht) (by positivity) ha.le)
  · rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hh hj).trans ?_
    rw [← mul_assoc,mul_comm C.J]
    exact mul_le_mul (C.bound _ hs) (C.den _ ht) (by positivity) C.bp.le

variable [NeZero d]

theorem index_bound (h : θ ∈ C.angles s t) : idx C.P θ ≤ C.K := by
  have hp := C.prec
  refine Nat.le_floor ((le_div_iff₀ (by positivity)).mpr ?_)
  rw [mul_comm];exact (C.index_prod h).1

theorem sep (h : θ ∈ C.angles s t) (h' : φ ∈ C.angles s t) (hne : θ ≠ φ) :
    C.J*(C.P:ℝ)^3/(C.B*C.A^3) ≤ |(θ:ℝ)-φ| := by
  have ha := C.ap;have hb := C.bp;have hp := C.prec
  have hh := mul_le_mul (C.index_prod h).2 (C.index_prod h').1 (by positivity) (by positivity)
  have he : 1 ≤ |(θ:ℝ)-φ| * C.P*idx C.P θ*idx C.P φ := by
    by_contra! hlt
    have hu : (C.P:ℚ)*θ = C.P*φ := by
      apply rat_gap
      rw [Rat.cast_mul,Rat.cast_mul,Rat.cast_natCast,← mul_sub,abs_mul,abs_of_pos hp,mul_comm (C.P:ℝ)]
      exact hlt
    exact hne (mul_left_cancel₀ (by have := C.Ppos;positivity) hu)
  have hj := zero_lt_one.trans_le C.j1
  rw [div_le_iff₀ (by positivity)]
  have hz := mul_le_mul_of_nonneg_left hh (abs_nonneg ((θ:ℝ)-φ))
  have hz' := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ C.J*(C.P:ℝ)^3)
  linarith

theorem angles_bound (s t : ℤ) : ((C.angles s t).card:ℝ) ≤ C.breadth := by
  have ha := C.ap;have hb := C.bp;have hp := C.prec
  have hx := C.xp;have hj := zero_lt_one.trans_le C.j1
  refine (packing (fun x : ℚ => (x:ℝ)) (by positivity)
    (by positivity : 0 ≤ 16*C.J/C.X) ?_ (fun _ h _ h' hn => C.sep h h' hn)).trans_eq ?_
  · have hh (i : ℚ) (hi : i ∈ C.angles s t) :
        |C.g s-C.g t-i| ≤ 8*C.J/C.X := by
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
      exact (C.angle_close hr).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (C.index_le hr) (by norm_num)) hx.le)
    intro i hi j hj
    rw [show 16*C.J/C.X=8*C.J/C.X+8*C.J/C.X by ring]
    linarith [(abs_le.mp (hh i hi)).1,(abs_le.mp (hh j hj)).2]
  · unfold breadth;field_simp

end Sheet

end
end
end Collisions.Pairs
