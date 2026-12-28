module

public import MixedCube.SecondRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Sizes of the offsets, slopes and minors -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ μ : Type*} {s₀ t₀ : Finset ι} {f : ι → κ} {g₀ : ι → μ}
  {a b c d p q r s t u v g k l m n z e j h : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ S ρ : ℝ} {p₀ m₀ i₀ j₀ : ℕ}

variable {w : Stage} {e₁ e₂ e₃ : Link} {z₁ z₂ : Atom} {F ξ γ : ℤ → ℂ}
  {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
  {m₁ m₂ n₁ n₂ q₁ q₂ p₁ p₂ r₁ r₂ j₁ j₂ k₁ k₂ b₁ b₂ : ℤ}

variable {I₁ I₂ I₃ : Finset Link} {F₁ F₂ : Finset Atom} {w₁ w₂ : Stage}
  {l₁ l₂ u₁ u₂ s₁ s₂ t₁ t₂ : ℤ}

variable {o o₁ o₂ o₃ : Row} {O O₁ O₂ : Finset Row} {r₀ : ℤ}


theorem Stage.v_ratio (w : Stage) : w.V^2 ≤ w.x^2*w.A*w.T^2 := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have he : w.T/w.S ≤ w.x*w.T := by
    rw [div_le_iff₀ w.sp];linarith [mul_le_mul_of_nonneg_left w.sLo w.tp.le]
  rcases le_total (w.T/w.S) 1 with h|h
  · rw [Stage.V,max_eq_left h,one_pow,mul_assoc,mul_comm w.A]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ w.xone) w.tLo
  rw [Stage.V,max_eq_right h]
  refine (pow_le_pow_left₀ (by positivity) he 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) w.aone) (sq_nonneg _)

namespace Band
variable (h₀ : Band w G R J)
include h₀

theorem r_safe {k : ℕ} (hk : k ≤ 90000) : w.x^k*R ≤ w.L^2 := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  refine (mul_le_mul_of_nonneg_left h₀.r_upper (pow_nonneg w.xp.le k)).trans ?_
  have he := w.margin (by omega : k+4 ≤ 100000) (by decide : 0 ≤ 23)
  rw [pow_add,pow_zero,mul_one] at he
  linarith [mul_le_mul_of_nonneg_right he w.lp.le]

theorem j_safe {k : ℕ} (hk : k ≤ 90000) : w.x^k*J ≤ w.L^2 := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  refine (mul_le_mul_of_nonneg_left h₀.j_upper (pow_nonneg w.xp.le k)).trans ?_
  have he := w.margin (by omega : k+6 ≤ 100000) (by decide : 2 ≤ 23)
  rw [pow_add] at he
  linarith [mul_le_mul_of_nonneg_right he w.lp.le]

theorem minor_safe {k : ℕ} (hk : k ≤ 90000) :
    w.x^k*w.A*(R*J/w.L) ≤ w.L^2 := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have he := w.margin (by omega : k+4 ≤ 100000) (by decide : 1 ≤ 23)
  rw [pow_add,pow_one] at he
  rw [← mul_div_assoc,div_le_iff₀ w.lp]
  refine (mul_le_mul_of_nonneg_left h₀.step_bound (by positivity : 0 ≤ w.x^k*w.A)).trans ?_
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w.sp.le w.sHi 2)
    (show 0 ≤ w.x^k*w.A*(w.x^2*w.L^2) by positivity)
  linarith [mul_le_mul_of_nonneg_right he (sq_nonneg w.L)]

theorem r_small : R ≤ w.L^2 := by simpa using h₀.r_safe (by decide : 0 ≤ 90000)
theorem j_small : J ≤ w.L^2 := by simpa using h₀.j_safe (by decide : 0 ≤ 90000)

theorem slope : J/R ≤ w.x^5*w.A^3 := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hh : J ≤ 4*w.x^2*R*w.V^2*w.A^2/w.T^2 := by
    rw [h₀.step,div_le_div_iff₀ w.tp (by positivity)]
    have hi := mul_le_mul h₀.cut h₀.g_upper hG.le (by positivity)
    linarith [mul_le_mul_of_nonneg_right hi w.tp.le]
  rw [div_le_iff₀ hR]
  refine hh.trans ((div_le_iff₀ (by positivity)).mpr ?_)
  have hu : 4*w.x^4 ≤ w.x^5 := by rw [pow_succ' w.x 4];gcongr;linarith [w.large]
  linarith [mul_le_mul_of_nonneg_left w.v_ratio (show 0 ≤ 4*w.x^2*R*w.A^2 by positivity),
    mul_le_mul_of_nonneg_right hu (show 0 ≤ w.A^3*R*w.T^2 by positivity)]

theorem slope_low : 1/w.L^3 ≤ J/R := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  rw [div_le_div_iff₀ (by positivity) hR,one_mul]
  exact h₀.r_small.trans ((w.lmono (by decide)).trans
    (le_mul_of_one_le_left (by positivity) h₀.j_one))

theorem scales {K : ℝ} (hk : 1 ≤ K) : Scales K G w.L R J :=
  ⟨hk,h₀.gone,w.lone,h₀.rone,h₀.j_one⟩

end Band

end
end
end Collisions.Bilinear
