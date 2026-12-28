module

public import MixedCube.DiscardBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Power margins in the transfer from moments to equal labels -/

namespace Collisions.Labels
open Finset Complements Graph Pairs
open scoped Classical

@[expose] public section
noncomputable section

variable {M N R T b : ℝ} {S : Finset ℤ} {E F : Finset Edge} {p d : ℕ}
  {f g : ℤ → ℝ} {Q : Edge → ℕ} {i w : ℚ} {e : Edge}

abbrev caps (R T : ℝ) := T^6*R^5
abbrev allowance (R T : ℝ) := T^9*R^6
abbrev Limits (M N R T : ℝ) := Parameters M N (caps R T) (allowance R T) T


variable (h : Scale M N R T)
include h

theorem limits_small : 32*allowance R T < M*N :=
  lt_of_lt_of_le (by unfold allowance; have := h.tp;have := h.rp
                     linarith [show 0 < T^9*R^6 by positivity])
    (h.xB (by norm_num : (33:ℝ) ≤ 10^24) (by decide : 9 < 4096) (by decide : 6 ≤ 20))

theorem limits_upper : caps R T ≤ M*N := by
  simpa using h.xB (by norm_num : (1:ℝ) ≤ 10^24)
    (by decide : 6 < 4096) (by decide : 5 ≤ 20)

theorem cube_error : allowance R T*(caps R T)^3 ≤ R*(M*N) := by
  have hr := h.rp
  have he := h.xB (by norm_num : (1:ℝ) ≤ 10^24)
    (by decide : 27 < 4096) (by decide : 20 ≤ 20)
  exact le_trans (by unfold allowance caps; exact le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left he hr.le)

theorem grid_error (hP : Limits M N R T p) :
    (caps R T)^2*(T^32*R^2) ≤ p := by
  have ht := h.tp
  apply le_of_mul_le_mul_left _ ht
  have he := h.xB (by norm_num : (1:ℝ) ≤ 10^24)
    (by decide : 45 < 4096) (by decide : 12 ≤ 20)
  exact le_trans (by unfold caps; exact le_of_eq (by ring)) (he.trans hP.lower)

theorem caps_fit (hl : T^64*R^9 ≤ M) : caps R T ≤ M := by
  refine le_trans ?_ hl
  simpa using h.mono (by norm_num : (1:ℝ) ≤ 10^24)
    (by decide : 6 < 64) (by decide : 5 ≤ 9)

theorem root_fit (hl : T^64*R^9 ≤ M) (hd : (d:ℝ) ≤ caps R T) :
    Real.sqrt d*d ≤ M := by
  apply le_of_sq_le_sq _ h.mp.le
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg d),← pow_succ']
  refine (pow_le_pow_left₀ (by positivity) hd 3).trans ?_
  refine le_trans ?_ (pow_le_pow_left₀ (by have := h.tp;have := h.rp; positivity) hl 2)
  exact (by unfold caps; ring_nf
            simpa using h.mono (by norm_num : (1:ℝ) ≤ 10^24)
              (by decide : 18 < 128) (by decide : 15 ≤ 18))

theorem root_save (hd : (d:ℝ) ≤ caps R T)
    (hs : M ≤ T^64*R^9 → (d:ℝ) ≤ T^6*R^4) :
    Real.sqrt d*(T^32*R^2) ≤ M := by
  have ht := h.tp;have hr := h.rp
  rcases le_total M (T^64*R^9) with hl|hl
  · have hh : Real.sqrt d ≤ T^3*R^2 := by
      rw [Real.sqrt_le_left (by positivity)]
      exact (hs hl).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans (le_trans
      (by exact le_of_eq (by ring)) (h.mB (by norm_num : (1:ℝ) ≤ 10^24)
        (by decide : 35 < 2048) (by decide : 4 ≤ 4)))
  · have hh : Real.sqrt d ≤ caps R T := by
      refine (Real.sqrt_le_left (by unfold caps; positivity)).mpr (hd.trans ?_)
      exact le_self_pow₀ (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ h.one) (one_le_pow₀ h.density)) (by decide)
    refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans (le_trans ?_ hl)
    exact le_trans (by unfold caps;exact le_of_eq (by ring))
      (h.mono (by norm_num : (1:ℝ) ≤ 10^24) (by decide : 38 < 64) (by decide : 7 ≤ 9))

end
end
end Collisions.Labels
