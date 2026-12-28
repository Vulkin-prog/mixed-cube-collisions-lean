module

public import MixedCube.BilinearRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Uniform size bounds for the lengths and the large representative -/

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


namespace Stage
variable (w : Stage)

theorem al : w.A ≤ w.L := by
  rw [← w.scale]
  exact (le_self_pow₀ w.aone (by decide)).trans
    (le_mul_of_one_le_left (by have := w.ap;positivity) (one_le_pow₀ w.base))

theorem main_margin {k : ℕ} (hk : k ≤ 100000) : w.x^k*w.P^2*w.A^23 ≤ w.L := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  rw [← w.scale]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (w.small hk)
    (sq_nonneg _)) (by positivity)).trans_eq (by ring)

theorem margin {k j : ℕ} (hk : k ≤ 100000) (hj : j ≤ 23) :
    w.x^k*w.P^2*w.A^j ≤ w.L := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w.aone hj)
    (by positivity)).trans (w.main_margin hk)

theorem pl : w.x*w.P ≤ w.L := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have ht := w.margin (by decide : 1 ≤ 100000) (by decide : 0 ≤ 23)
  rw [pow_one,pow_zero,mul_one] at ht
  exact (mul_le_mul_of_nonneg_left (le_self_pow₀ w.base (by decide)) w.xp.le).trans ht

theorem sl : w.S ≤ w.L := w.sHi.trans w.pl
theorem tl : w.T ≤ w.L := w.tHi.trans w.pl

theorem s_sq : w.S^2 ≤ w.L := by
  have ht := w.margin (by decide : 2 ≤ 100000) (by decide : 0 ≤ 23)
  rw [pow_zero,mul_one,← mul_pow] at ht
  exact (pow_le_pow_left₀ w.sp.le w.sHi 2).trans ht

theorem t_sq : w.T^2 ≤ w.L := by
  have ht := w.margin (by decide : 2 ≤ 100000) (by decide : 0 ≤ 23)
  rw [pow_zero,mul_one,← mul_pow] at ht
  exact (pow_le_pow_left₀ w.tp.le w.tHi 2).trans ht

theorem t_small : 1 ≤ w.T*w.A := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [one_pow,mul_pow]
  exact w.tLo.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ w.aone (by decide)) (sq_nonneg _))

theorem n_low : w.Y ≤ w.L*w.N := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hx : w.x*w.S ≤ w.L := calc
    _ ≤ w.x*(w.x*w.P) := mul_le_mul_of_nonneg_left w.sHi w.xp.le
    _ = w.x^2*w.P := by ring
    _ ≤ w.x^2*w.P^2 := mul_le_mul_of_nonneg_left (le_self_pow₀ w.base (by decide)) (sq_nonneg _)
    _ ≤ _ := by simpa using w.margin (by decide : 2 ≤ 100000) (by decide : 0 ≤ 23)
  exact w.nLo.trans ((le_of_eq (by ring : w.x*w.N*w.S = w.x*w.S*w.N)).trans
    (mul_le_mul_of_nonneg_right hx w.np.le))

theorem n_high : w.N ≤ w.x^2*w.Y := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have := mul_le_mul_of_nonneg_left w.sLo w.np.le
  have := mul_le_mul_of_nonneg_left w.nHi w.xp.le
  linarith

theorem n_global : w.N ≤ w.L*w.Y :=
  w.n_high.trans (mul_le_mul_of_nonneg_right ((w.small (by decide)).trans w.al) w.yp.le)

theorem m_low : w.Y ≤ w.x*w.M := by
  have hh := mul_le_mul_of_nonneg_left w.sLo w.yp.le
  unfold Stage.M;linarith
theorem q_low : w.Y ≤ w.A*w.Q := by
  have hh := mul_le_mul_of_nonneg_left w.t_small w.yp.le
  unfold Stage.Q;linarith
theorem m_high : w.M ≤ w.L*w.Y :=
  (mul_le_mul_of_nonneg_left w.sl w.yp.le).trans_eq (mul_comm ..)
theorem q_high : w.Q ≤ w.L*w.Y :=
  (mul_le_mul_of_nonneg_left w.tl w.yp.le).trans_eq (mul_comm ..)
theorem mn : w.M*w.N ≤ w.x*w.Y^2 := by
  have := mul_le_mul_of_nonneg_left w.nHi w.yp.le
  unfold Stage.M;linarith
theorem height : |(w.a:ℝ)| ≤ w.x^2*w.Y^2 :=
  w.target.trans (by rw [mul_assoc w.x];exact (mul_le_mul_of_nonneg_left w.mn w.xp.le).trans_eq (by ring))
end Stage

end
end
end Collisions.Bilinear
