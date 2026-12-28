module

public import MixedCube.FarNeighbours
public import MixedCube.DivisorLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Parameters and elementary bounds for the opening edges -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

/-- R is the reciprocal of the graph density. The auxiliary T will be taken
to be an arbitrarily small positive power of X = MN. -/
structure Scale (M N R T : ℝ) : Prop where
  big : 10^24 ≤ T
  density : 1 ≤ R
  order : M ≤ N
  left : T^2048*R^4 ≤ M
  right : T^2048*R^10 ≤ N
  full : T^4096*R^20 ≤ M*N
  budget : Budget (M*N) T
  log : 1 + Real.log (8*M) ≤ T

def width (M R T : ℝ) := M/(T^3*R^3)
def quota (M R T : ℝ) := M/(T*R^2)

theorem power_compare {x y c : ℝ} {i j k l : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hc : c ≤ x) (hi : i < k) (hj : j ≤ l) : c*x^i*y^j ≤ x^k*y^l := by
  have hp := zero_lt_one.trans_le hx
  have hq := zero_lt_one.trans_le hy
  have he : c*x^i ≤ x^k := by
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hx hi
  exact mul_le_mul he (pow_le_pow_right₀ hy hj) (by positivity) (by positivity)

variable {M N R T : ℝ} {E : Finset (ℤ × ℤ)} {r s t l m : ℤ}

namespace Scale
variable (h : Scale M N R T)
include h

theorem one : 1 ≤ T := h.budget.one
theorem tp : 0 < T := h.budget.pos
theorem rp : 0 < R := zero_lt_one.trans_le h.density

theorem mono {c : ℝ} {i j k l : ℕ} (hc : c ≤ 10^24)
    (hi : i < k) (hj : j ≤ l) : c*T^i*R^j ≤ T^k*R^l :=
  power_compare h.one h.density (hc.trans h.big) hi hj

theorem mB {c : ℝ} {i j : ℕ} (hc : c ≤ 10^24) (hi : i < 2048) (hj : j ≤ 4) :
    c*T^i*R^j ≤ M := (h.mono hc hi hj).trans h.left

theorem nB {c : ℝ} {i j : ℕ} (hc : c ≤ 10^24) (hi : i < 2048) (hj : j ≤ 10) :
    c*T^i*R^j ≤ N := (h.mono hc hi hj).trans h.right

theorem xB {c : ℝ} {i j : ℕ} (hc : c ≤ 10^24) (hi : i < 4096) (hj : j ≤ 20) :
    c*T^i*R^j ≤ M*N := (h.mono hc hi hj).trans h.full

theorem m1 : 1 ≤ M := by
  simpa using h.mB (by norm_num : (1:ℝ) ≤ 10^24)
    (by decide : 0 < 2048) (by decide : 0 ≤ 4)
theorem mp : 0 < M := zero_lt_one.trans_le h.m1
theorem n1 : 1 ≤ N := h.m1.trans h.order
theorem np : 0 < N := h.mp.trans_le h.order
theorem mx : M ≤ M*N := le_mul_of_one_le_right h.mp.le h.n1

theorem window : 100000*R ≤ width M R T := by
  have ht := h.tp
  have hr := h.rp
  rw [width,le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring)) (h.mB (by norm_num : (100000:ℝ) ≤ 10^24)
    (by decide : 3 < 2048) (by decide : 4 ≤ 4))

theorem wp : 0 < width M R T := by linarith [h.window,h.rp]
theorem wm : width M R T ≤ M :=
  div_le_self h.mp.le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.one)
    (one_le_pow₀ h.density))
theorem long : 100000*R ≤ M := h.window.trans h.wm
theorem qp : 0 < quota M R T := div_pos h.mp (mul_pos h.tp (sq_pos_of_pos h.rp))
theorem logM : 1+Real.log M ≤ T :=
  le_trans (add_le_add le_rfl (Real.log_le_log h.mp (by linarith [h.mp]))) h.log

end Scale

end
end
end Collisions.Graph
