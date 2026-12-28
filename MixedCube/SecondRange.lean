module

public import MixedCube.RatioBins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The remaining two scales in the second Cauchy step -/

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


structure Band (w : Stage) (G R J : ℝ) : Prop where
  gone : 1 ≤ G
  rone : 1 ≤ R
  step : J = w.L*G*w.S/w.T
  grow : G*R ≤ w.x^2*w.L*w.S*w.T
  cut : w.L*w.S*w.T ≤ 2*R*w.V*w.A

theorem band_of_part (hg : 1 ≤ G) (hr : 1 ≤ R) (ho : o ∈ part w G R) :
    Band w G R (w.L*G*w.S/w.T) := by
  obtain ⟨hv,hh,hl,hu⟩ := mem_part.mp ho
  refine ⟨hg,hr,rfl,?_,?_⟩
  · have hp := hl.1
    rw [abs_of_pos (by exact_mod_cast hv.gp : 0 < (o.g:ℝ))] at hp
    exact (mul_le_mul hp hu.1 (by linarith) (by linarith)).trans hv.grow
  rw [Stage.cut,div_le_iff₀ (mul_pos w.vp w.ap)] at hh
  rw [mul_assoc (2*R)]
  exact hh.trans (mul_le_mul_of_nonneg_right hu.2.le (mul_pos w.vp w.ap).le)

namespace Band
variable (h₀ : Band w G R J)
include h₀

theorem gp : 0 < G := zero_lt_one.trans_le h₀.gone
theorem rp : 0 < R := zero_lt_one.trans_le h₀.rone
theorem jp : 0 < J := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have := h₀.gp;rw [h₀.step];positivity

theorem g_upper : G ≤ 2*w.x^2*w.V*w.A := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have := h₀.gp
  apply le_of_mul_le_mul_right _ (mul_pos (mul_pos w.lp w.sp) w.tp)
  linarith [mul_le_mul_of_nonneg_left h₀.cut h₀.gp.le,
    mul_le_mul_of_nonneg_right h₀.grow (mul_pos w.vp w.ap).le]

theorem g_bound : G ≤ w.x^5*w.P*w.A := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  refine h₀.g_upper.trans ?_
  calc
    _ ≤ w.x*w.x^2*(w.x^2*w.P)*w.A := by
      gcongr
      · linarith [w.large]
      · exact w.v_upper
    _ = _ := by ring

theorem step_bound : R*J ≤ w.x^2*w.L^2*w.S^2 := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  rw [h₀.step,← mul_div_assoc,div_le_iff₀ w.tp]
  linarith [mul_le_mul_of_nonneg_right h₀.grow (mul_pos w.lp w.sp).le]

theorem g_small : G ≤ w.L := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  calc
    _ ≤ w.x^5*w.P*w.A := h₀.g_bound
    _ ≤ w.x^5*w.P^2*w.A^1 := by rw [pow_one];gcongr;exact le_self_pow₀ w.base (by decide)
    _ ≤ _ := w.margin (by decide) (by decide)

theorem r_upper : R ≤ w.x^4*w.L*w.P^2 := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have := h₀.rp
  refine (le_mul_of_one_le_left h₀.rp.le h₀.gone).trans (h₀.grow.trans ?_)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left w.sHi (by positivity : 0 ≤ w.x^2*w.L))
    w.tHi w.tp.le (by positivity)).trans_eq (by ring)

theorem j_upper : J ≤ w.x^6*w.L*w.P^2*w.A^2 := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have := h₀.gp
  rw [h₀.step,div_le_iff₀ w.tp]
  calc
    _ ≤ w.L*(w.x^5*w.P*w.A)*(w.x*w.P) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h₀.g_bound w.lp.le) w.sHi w.sp.le (by positivity)
    _ = w.x^6*w.L*w.P^2*w.A := by ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left w.t_small (show 0 ≤ w.x^6*w.L*w.P^2*w.A by positivity)]

theorem j_one : 1 ≤ J := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have ht : w.x*w.T ≤ w.L := by
    refine (mul_le_mul_of_nonneg_left w.tHi w.xp.le).trans ?_
    have he := w.margin (by decide : 2 ≤ 100000) (by decide : 0 ≤ 23)
    rw [pow_zero,mul_one] at he
    rw [← mul_assoc,← sq]
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ w.base (by decide)) (sq_nonneg _)).trans he
  rw [h₀.step,le_div_iff₀ w.tp]
  linarith [mul_le_mul_of_nonneg_left w.sLo w.tp.le,
    mul_le_mul_of_nonneg_right ht w.sp.le,
    mul_le_mul_of_nonneg_left h₀.gone (mul_pos w.lp w.sp).le]

end Band

end
end
end Collisions.Bilinear
