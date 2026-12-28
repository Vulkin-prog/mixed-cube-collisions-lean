module

public import MixedCube.ColumnRecovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Controlling both arms for the fixed-direction lemma -/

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

variable {i₁ i₂ : Code} {z₆ z₇ z₈ : Four} {D₅ D₆ D₇ : Finset Four} {e₀ c₀ : ℕ}


namespace Band
variable (h₀ : Band w G R J)
include h₀

theorem arm_safe {k : ℕ} (hk : k ≤ 89999) (ho : o ∈ part w G R) :
    w.x^k*|(o.r:ℝ)| ≤ w.L^2 ∧ w.x^k*|(o.j w:ℝ)| ≤ w.L^2 ∧
    w.x^k*|(o.k w:ℝ)| ≤ w.L^2 ∧ w.x^k*|((o.k w-o.j w:ℤ):ℝ)| ≤ w.L^2 := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hr := h₀.r_safe (show k+1 ≤ 90000 by omega)
  have hj := h₀.j_safe (show k+1 ≤ 90000 by omega)
  have h (z : ℝ) (hz : z ≤ 3000*(R+J)) : w.x^k*z ≤ w.L^2 := by
    refine (mul_le_mul_of_nonneg_left hz (by positivity)).trans ?_
    have he := mul_le_mul_of_nonneg_right (by linarith [w.large] : 6000 ≤ w.x)
      (show 0 ≤ w.x^k*(R+J) by positivity)
    rw [pow_succ] at hr hj
    linarith
  have he := h₀.offset_size ho
  have hd := h₀.shift_size ho
  refine ⟨h _ (by linarith [(mem_part.mp ho).2.2.2.2]),h _ (by linarith),h _ ?_,
    h _ (by linarith)⟩
  rw [Int.cast_sub] at hd
  have ha := abs_add_le ((o.k w:ℝ)-o.j w) (o.j w)
  rw [sub_add_cancel] at ha
  linarith

theorem arm_fit (ho : o ∈ part w G R) :
    (o.arm w).Admissible (w.Y^2) o.m (o.b w) o.t := by
  have hv := (mem_part.mp ho).1
  have ht := h₀.arm_safe (by decide : 0 ≤ 89999) ho
  rw [pow_zero,one_mul,one_mul,one_mul,one_mul] at ht
  have hu : w.Y^2 ≤ (w.Y^2)^2 := le_self_pow₀ (one_le_pow₀ w.yone) (by decide)
  have he : w.L^2 ≤ (w.Y^2)^2 := (pow_le_pow_left₀ w.lp.le w.ly 2).trans hu
  refine ⟨hv.prime,hv.prime.coprime_iff_not_dvd.mp hv.pr,(Stage.pool_global hv.p).trans hu,
    ht.1.trans he,ht.2.1.trans he,ht.2.2.1.trans he,hv.bp.ne',hv.ratio_div,hv.exclude,
    ?_,?_⟩
  · simp only [Row.arm,hv.exit_eq,dvd_mul_right]
  simp only [Row.arm,hv.exit_eq]
  exact mul_ne_zero hv.pp.ne' hv.yp.ne'

end Band

theorem Live.fits (h₁ : Live w G R z₃) (h₀ : Band w G R J) :
    Fits (w.Y^2) w.a (minor z₃) (Xcol z₃) (Zcol w z₃) (pairTag w z₃) := by
  have hu : w.Y^2 ≤ (w.Y^2)^2 := le_self_pow₀ (one_le_pow₀ w.yone) (by decide)
  exact ⟨_,_,_,_,h₁.location,(w.dyad_le w.n_global h₁.fst.n).trans hu,
    h₀.arm_fit h₁.left,h₁.t_eq ▸ h₀.arm_fit h₁.right⟩

end
end
end Collisions.Bilinear
