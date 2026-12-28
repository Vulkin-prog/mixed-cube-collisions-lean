module

public import MixedCube.StageBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Dyadic ranges and the two progression length ratios -/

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

theorem power (k : ℕ) (hk : k ≤ 100000) : w.x^k ≤ w.L := (w.small hk).trans w.al
theorem yl {k : ℕ} (hk : k ≤ 4800) : w.L^k ≤ w.Y := by
  rw [w.reserve.scale];exact w.lmono hk
theorem xy : w.x ≤ w.Y := w.xl.trans w.ly

theorem dyad_le (hh : H ≤ w.L*w.Y) (hm : m ∈ dyad H) : |(m:ℝ)| ≤ w.Y^2 := by
  have he := mem_dyad.mp hm
  have hp : 0 < (m:ℝ) := by linarith
  rw [abs_of_pos hp]
  have hx : 2*w.L ≤ w.Y :=
    (mul_le_mul_of_nonneg_right (by linarith [w.reserve.large] : 2 ≤ w.L) w.lp.le).trans
      ((sq w.L).symm.le.trans (w.yl (by decide)))
  exact he.2.trans ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans
    (by rw [← mul_assoc,sq];exact mul_le_mul_of_nonneg_right hx w.yp.le))

theorem a_le : |(w.a:ℝ)| ≤ w.Y^4 := by
  rw [show (4:ℕ) = 2+2 by rfl,pow_add]
  exact w.height.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ w.xp.le w.xy _) (sq_nonneg _))

theorem short : w.A < w.M := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  refine lt_of_mul_lt_mul_left ?_ w.xp.le
  exact (mul_le_mul w.xl w.al w.ap.le w.lp.le).trans_lt ((sq w.L).symm ▸
    (pow_lt_pow_right₀ (by linarith [w.reserve.large] : 1 < w.L)
      (by decide : 2 < 4800)).trans_le (w.reserve.scale ▸ w.m_low))

theorem dyadic_large (hh : w.Y ≤ w.L*H) : w.L^4799 ≤ H := by
  refine le_of_mul_le_mul_left ?_ w.lp
  rw [← pow_succ' w.L 4799];exact w.reserve.scale.symm.le.trans hh

theorem m_ge : w.L^4799 ≤ w.M :=
  w.dyadic_large (w.m_low.trans (mul_le_mul_of_nonneg_right w.xl w.mp.le))
theorem n_ge : w.L^4799 ≤ w.N := w.dyadic_large w.n_low
theorem q_ge : w.L^4799 ≤ w.Q :=
  w.dyadic_large (w.q_low.trans (mul_le_mul_of_nonneg_right w.al w.qp.le))

theorem mone : 1 ≤ w.M := (one_le_pow₀ w.lone).trans w.m_ge
theorem none : 1 ≤ w.N := (one_le_pow₀ w.lone).trans w.n_ge
theorem qone : 1 ≤ w.Q := (one_le_pow₀ w.lone).trans w.q_ge

theorem ratio_left : w.S ≤ w.U*w.T :=
  (div_le_iff₀ w.tp).mp (le_max_right ..)
theorem ratio_right : w.T ≤ w.V*w.S :=
  (div_le_iff₀ w.sp).mp (le_max_right ..)
theorem ratio_eq : w.U*w.T = w.V*w.S := by
  unfold Stage.U Stage.V
  rw [max_mul_of_nonneg _ _ w.tp.le,max_mul_of_nonneg _ _ w.sp.le,one_mul,one_mul,
    div_mul_cancel₀ _ w.tp.ne',div_mul_cancel₀ _ w.sp.ne',max_comm]
theorem mul_ratio : w.M ≤ w.U*w.Q :=
  (mul_le_mul_of_nonneg_left w.ratio_left w.yp.le).trans_eq (by unfold Stage.Q;ring)

theorem u_upper : w.U ≤ w.L^2 := by
  refine max_le (one_le_pow₀ w.lone) ((div_le_iff₀ w.tp).mpr (w.sl.trans ?_))
  rw [sq,mul_assoc]
  exact le_mul_of_one_le_right w.lp.le (by rw [mul_comm];exact w.t_small.trans (mul_le_mul_of_nonneg_left w.al w.tp.le))

theorem v_upper : w.V ≤ w.x^2*w.P := by
  have hh := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) w.xone) w.base
  refine max_le hh ((div_le_iff₀ w.sp).mpr (w.tHi.trans ?_))
  have hi := mul_le_mul_of_nonneg_left w.sLo (mul_nonneg w.xp.le w.pp.le)
  linarith

end Stage

theorem pos_dyad (hm : m ∈ dyad M) : 0 < m := by
  have he := mem_dyad.mp hm
  exact Int.cast_pos.mp (by linarith : 0 < (m:ℝ))

theorem dyad_ways (f : ι → ℤ) (hm : 1 ≤ M) (hf : ∀ i ∈ s₀, f i ∈ dyad M) :
    Ways s₀ f (6*M) := by
  rw [show 6*M = 3*(2*M) by ring]
  refine ways_abs _ (by linarith) fun i hi => ?_
  have hh := mem_dyad.mp (hf i hi)
  rw [abs_of_pos (by linarith : 0 < (f i:ℝ))];exact hh.2

end
end
end Collisions.Bilinear
