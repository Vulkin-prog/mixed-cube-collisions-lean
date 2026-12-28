module

public import MixedCube.LossMargins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Uniform estimates for the three secondary terms of the moment bound -/

namespace Collisions.Labels
open Finset Complements Graph Pairs
open scoped Classical

@[expose] public section
noncomputable section

variable {M N R T b : ℝ} {S : Finset ℤ} {E F : Finset Edge} {p d : ℕ}
  {f g : ℤ → ℝ} {Q : Edge → ℕ} {i w : ℚ} {e : Edge}


variable (h : Scale M N R T)
include h

theorem error_envelope (hP : Limits M N R T p) (hd : 0 < d)
    {Y : ℝ} (hy : 0 < Y) (hz : (caps R T)^2*Y ≤ p*(d:ℝ)^2)
    (hu : Real.sqrt d*Y ≤ M) (hv : R*Y ≤ M*d) (V : ℝ) :
    envelope M N (caps R T) (allowance R T) p d V ≤ M*V+3*M^3/Y := by
  have hm := h.mp;have hn := h.np;have hp := hP.pos;have hr := h.rp
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hs : Real.sqrt d ≤ d := (Real.sqrt_le_left (by positivity)).mpr
    (le_self_pow₀ hd' (by decide))
  have h1 : M^3*caps R T^2/(p*(d:ℝ)^2) ≤ M^3/Y := by
    rw [div_le_div_iff₀ (by positivity) hy,mul_assoc]
    exact mul_le_mul_of_nonneg_left hz (by positivity)
  have h2 : M^2*Real.sqrt d ≤ M^3/Y := by
    rw [le_div_iff₀ hy,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ M^2)).trans_eq (by ring)
  have h3 : M^2*Real.sqrt d*(allowance R T*(caps R T)^3/((d:ℝ)^3*(M*N))) ≤ M^3/Y := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hy]
    have he := mul_le_mul hs (cube_error h)
      (by have := h.tp; unfold caps allowance; positivity) (by positivity)
    have hh := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ M^2*Y)
    have hc := mul_le_mul_of_nonneg_left (hv.trans
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hd' (by decide : (2:ℕ) ≠ 0)) hm.le))
      (by positivity : 0 ≤ M^2*d*(M*N))
    linarith
  rw [envelope,mul_add,mul_one]
  linarith [show 3*M^3/Y = 3*(M^3/Y) by ring]

theorem large_envelope (hP : Limits M N R T p) (hd : 0 < d)
    (ha : (d:ℝ) ≤ caps R T) (hl : T^64*R^9 ≤ M) :
    envelope M N (caps R T) (allowance R T) p d (M^2/d) ≤ 4*M^3/d := by
  have he : (caps R T)^2 ≤ p := (le_mul_of_one_le_right (sq_nonneg _)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.one) (one_le_pow₀ h.density))).trans
      (grid_error h hP)
  have hz : (caps R T)^2*d ≤ p*(d:ℝ)^2 :=
    mul_le_mul he (le_self_pow₀ (by exact_mod_cast hd) (by decide)) (by positivity) (by positivity)
  have hh : R ≤ M := le_trans (by linarith [h.rp]) h.long
  exact (error_envelope h hP hd (by positivity) hz (root_fit h hl ha)
    (mul_le_mul_of_nonneg_right hh (by positivity)) _).trans_eq (by ring)

theorem saved_envelope (hP : Limits M N R T p) (hd : 0 < d)
    (ha : (d:ℝ) ≤ caps R T) (hs : M ≤ T^64*R^9 → (d:ℝ) ≤ T^6*R^4) (V : ℝ) :
    envelope M N (caps R T) (allowance R T) p d V ≤ M*V+3*M^3/(T^32*R^2) := by
  have ht := h.tp;have hr := h.rp
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  refine error_envelope h hP hd (by positivity) ((grid_error h hP).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hd'))) (root_save h ha hs) ?_ V
  exact le_trans (le_trans (by exact le_of_eq (by ring))
    (h.mB (by norm_num : (1:ℝ) ≤ 10^24) (by decide : 32 < 2048) (by decide : 3 ≤ 4)))
    (le_mul_of_one_le_right h.mp.le hd')

end
end
end Collisions.Labels
