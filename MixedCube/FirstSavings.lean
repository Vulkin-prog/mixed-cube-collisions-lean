module

public import MixedCube.FirstExceptions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Savings for deletions from the first matching -/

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


namespace Stage
variable (w : Stage)

theorem v_saved (k : ℕ) (hk : k ≤ 99996) (j : ℕ) (hj : j ≤ 23) :
    w.x^k*w.V^2*w.A^j ≤ w.L := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  calc
    _ ≤ w.x^k*(w.x^2*w.P)^2*w.A^j := by gcongr;exact w.v_upper
    _ = w.x^(k+4)*w.P^2*w.A^j := by rw [pow_add];ring
    _ ≤ _ := w.margin (by omega) hj

theorem Wpos : 0 < w.W₀ := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  unfold Stage.W₀;positivity

theorem cost_bad : badCost w ≤ w.W₀/w.A^23 := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have he : badCost w = 110592*w.x^2*w.V^2/w.L*w.W₀ := by
    unfold badCost Stage.Q Stage.W₀
    have ht := congrArg (fun z : ℝ => z^2) w.ratio_eq
    field_simp
    linarith
  rw [he,div_mul_eq_mul_div,div_le_div_iff₀ w.lp (by positivity)]
  have hs : 110592*w.x^2*w.V^2*w.A^23 ≤ w.L := by
    have hc : 110592*w.x^2 ≤ w.x^3 := by
      rw [pow_succ' w.x 2];gcongr;linarith [w.large]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
      (by positivity)).trans (w.v_saved _ (by decide) _ (by decide))
  linarith [mul_le_mul_of_nonneg_right hs w.Wpos.le]

theorem cost_equal : equalCost w ≤ w.W₀/w.A^21 := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have he : equalCost w ≤ w.x*w.A * badCost w := by
    have hh := mul_le_mul_of_nonneg_left w.q_low (sq_nonneg w.x)
    have ht : w.N ≤ w.x^2*w.A*w.Q := w.n_high.trans (by linarith)
    unfold equalCost badCost
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 6)) (by positivity))
      (by positivity)) ?_
    field_simp
    linarith [w.xp]
  exact he.trans ((mul_le_mul_of_nonneg_left w.cost_bad (by positivity)).trans (by have := w.Wpos;field_simp;exact w.xa))

end Stage

end
end
end Collisions.Bilinear
