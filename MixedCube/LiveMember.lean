module

public import MixedCube.LiveModulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # The two simultaneous congruences and the last choice of g -/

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

variable {D₂ D₃ D₄ : Finset (Row × Row)} {z₃ z₄ z₅ : Row × Row}
  {F₀ : ZMod p₀ → ℂ}


theorem Row.Valid.side (h : o.Valid w) (hs : (i₀:ℤ) = o.s) :
    Second.Side w.a i₀ o.l (o.arm w) (o.t,o.v w) := by
  refine ⟨?_,?_,h.lr.symm,h.pr.mul_right h.pt⟩
  · rw [hs];exact ⟨_,h.line⟩
  refine ⟨o.s*o.y,?_⟩
  simp only [hs,Row.arm]
  linear_combination -o.r*h.bezout - o.s*h.k_eq

namespace Live
variable (h₁ : Live w G R z₃)
include h₁

theorem hit (h₀ : Band w G R J) :
    Second.Hit w.a w.x J (encode w z₃).data (encode w z₃).z := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  refine ⟨?_,?_,?_,?_,h₁.fst.side h₁.s_cast,?_⟩
  · rw [h₁.s_cast]
    exact ⟨z₃.1.u w,by simp only [encode];linarith [h₁.fst.bezout]⟩
  · rw [h₁.s_real]
    exact (h₀.t_size h₁.left).trans (mul_le_mul_of_nonneg_right
      (by linarith [w.large]) (by exact_mod_cast h₁.fst.sp.le : 0 ≤ (z₃.1.s:ℝ)))
  · rw [h₁.s_real,h₁.s_cast]
    change |((z₃.1.j w*z₃.1.s+z₃.1.r*z₃.1.v w:ℤ):ℝ)| ≤ _
    rw [← h₁.fst.j_eq]
    exact (h₀.lm_size h₁.left).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [w.large]) hJ.le)
      (by exact_mod_cast h₁.fst.sp.le))
  · rw [h₁.s_cast]
    exact ⟨_,h₁.fst.j_eq.symm⟩
  have he := h₁.snd.side (h₁.s_cast.trans h₁.s_eq.symm)
  rw [h₁.l_eq,h₁.v_eq,h₁.t_eq] at he
  exact he

theorem encoded_diff :
    (encode w z₃).data.difference w.a (encode w z₃).z =
      z₃.1.r*z₃.1.l*(z₃.1.m*z₃.1.n-w.a) := by
  rw [Second.Base.difference,h₁.s_cast]
  simp only [encode,Row.arm,← h₁.fst.j_eq,h₁.fst.line]
  ring

theorem member (h₀ : Band w G R J) :
    Second.Member w.Y w.x G w.L R J (w.Y*w.T/G) w.a (encode w z₃) := by
  refine ⟨h₁.range h₀,h₁.hit h₀,?_,?_,?_⟩
  · rw [h₁.encoded_diff]
    exact mul_ne_zero (mul_ne_zero h₁.fst.rn h₁.fst.lp.ne') (sub_ne_zero.mpr h₁.fst.off)
  · rw [h₁.encoded_diff,Int.cast_mul,Int.cast_mul,abs_mul,abs_mul]
    have hm := narrow_diff w.reserve.ytwo (short_bound (w.dyad_le w.m_high h₁.fst.m)
      (w.dyad_le w.n_global h₁.fst.n)) w.a_le
    have := w.yp
    refine (mul_le_mul (mul_le_mul h₁.fst.r_short (Stage.pool_global h₁.fst.l)
      (abs_nonneg _) (by positivity)) hm (abs_nonneg _) (by positivity)).trans ?_
    rw [← pow_add,← pow_add];exact w.ymono (by decide)
  rw [h₁.encoded_diff]
  exact dvd_mul_of_dvd_right h₁.fst.fst_dvd _

end Live

end
end
end Collisions.Bilinear
