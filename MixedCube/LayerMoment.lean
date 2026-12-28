module

public import MixedCube.LayerCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The second moment in one layer, with all dependencies explicit -/

namespace Collisions.Pairs
open Finset
open scoped Classical

@[expose] public section
noncomputable section

def envelope (M N A B : ℝ) (p d : ℕ) (V : ℝ) :=
  M*V+M^3*A^2/(p*(d:ℝ)^2) + M^2*Real.sqrt d*(1+B*A^3/((d:ℝ)^3*(M*N)))

theorem absorb {T m x y : ℝ} (ht : 10^24 ≤ T) (hm : m ≤ y) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    144*m+2*(T^2*(192*T^2*(16*y)+30000000*T^6*x)) ≤ T^9*(x+y) := by
  have hh : 1 ≤ T := by linarith
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hh (show 4 ≤ 8 by decide)) hy
  have h2 := le_mul_of_one_le_left hy (one_le_pow₀ (n := 8) hh)
  have h3 := mul_le_mul_of_nonneg_right ht (show 0 ≤ T^8*(x+y) by positivity)
  linarith [show 0 ≤ T^8*x by positivity,show 0 ≤ T^8*y by positivity]

namespace Sheet
variable {d : ℕ} [NeZero d] (C : Sheet d)

theorem layer_bound {V : ℝ} (hv : Alternative C.M C.S C.g d C.D V) :
    moment C.M C.E ≤ C.T^9*envelope C.M C.N C.A C.B C.p d V := by
  have hm := C.mp;have hn := C.np;have ht := C.tp;have hd := NeZero.pos d
  have ha := C.ap;have hb := C.bp;have hv' := hv.nonneg
  let W := 1+C.B*C.A^3/((d:ℝ)^3*(C.M*C.N))
  have hw : 1 ≤ W := le_add_of_nonneg_right (by positivity)
  have h1 : C.breadth ≤ 16*W := by
    refine C.breadth_le.trans ?_
    unfold X W
    rw [mul_add,← mul_div_assoc,← mul_assoc,← mul_assoc]
    linarith
  have h2 : C.M^2 ≤ C.M^2*Real.sqrt d*W :=
    (le_mul_of_one_le_right (sq_nonneg _)
      (Real.le_sqrt_of_sq_le (by rw [one_pow];exact_mod_cast hd))).trans
      (le_mul_of_one_le_right (by positivity) hw)
  have h3 : 192*C.T^2*C.M^2*Real.sqrt d*C.breadth ≤
      192*C.T^2*(16*(C.M^2*Real.sqrt d*W)) :=
    (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
  refine C.layer_cost.trans ?_
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add h3 (C.main_bound hv)) (sq_nonneg _))
      (by norm_num))) ?_
  exact absorb C.par.big h2 (by positivity) (h2.trans' (sq_nonneg _))

end Sheet

end
end
end Collisions.Pairs
