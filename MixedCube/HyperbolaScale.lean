module

public import MixedCube.ProgressionCompletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Uniform control of the translated rectangle error by its area -/

namespace Collisions.Bezout
open Finset Real Filter Residues.Hyperbola
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology

variable {q d i j m n r s k u v : ℕ} {a : (ZMod q)ˣ}
    {X Y Z A B C D E H K M N L U V Δ δ σ ε : ℝ} {S T : Finset ℤ}
    {b w x y : ℤ} {P : Finset (ℤ × ℤ)} {ι : Type*}

structure Control (q d : ℕ) (Δ Z : ℝ) : Prop where
  step : 0 < d
  width : 0 < Δ
  one : 1 ≤ Z
  size : Z^24 = q
  div : (q.divisors.card:ℝ) ≤ Z
  log : 1+Real.log q ≤ Z
  range : (d:ℝ)^2 ≤ Δ*Z^8

namespace Control

variable [NeZero q]
variable (h : Control q d Δ Z)
include h


omit [NeZero q] in
theorem pos : 0 < Z := zero_lt_one.trans_le h.one

omit [NeZero q] in
theorem enough : (d:ℝ) ≤ Δ*q := by
  refine (le_self_pow₀ (by exact_mod_cast h.step : (1:ℝ) ≤ d)
    (by decide : (2:ℕ) ≠ 0)).trans (h.range.trans ?_)
  rw [← h.size]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide : 8 ≤ 24)) h.width.le

omit [NeZero q] in
theorem area : Z^16 ≤ Δ*q/(d:ℝ)^2 := by
  have hd := h.step
  rw [le_div_iff₀ (by positivity),← h.size]
  exact (mul_le_mul_of_nonneg_left h.range (by positivity : 0 ≤ Z^16)).trans_eq (by ring)

theorem error (hc : 1 ≤ C) :
    cost q (3*C*q) (3*C*q) ≤ 84*C*(Δ*q/(d:ℝ)^2) := by
  have hp := NeZero.pos q
  have hC := zero_lt_one.trans_le hc
  have hz := h.pos
  have he : loss q ≤ 12*Z^2*Z^2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h.div 2)
      (by norm_num)) (pow_le_pow_left₀ (add_nonneg zero_le_one (log_q q)) h.log 2)
        (sq_nonneg _) (by positivity)
  have hh : √(q:ℝ) = Z^12 := by
    rw [← h.size,show (24:ℕ) = 12*2 from rfl,pow_mul,Real.sqrt_sq (by positivity)]
  have hs : 1+(3*C*q+3*C*q)/q ≤ 7*C := by
    rw [show (3*C*q+3*C*q)/q = 6*C by field_simp;ring]
    linarith
  rw [cost,hh]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ Z^12))
    hs (by positivity) (by positivity)).trans ?_
  exact le_trans (le_of_eq (by ring : _ = 84*C*Z^16))
    (mul_le_mul_of_nonneg_left h.area (by positivity))

end Control

end
end
end Collisions.Bezout
