module

public import MixedCube.ColumnData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Reading the offsets and shifts from the two positive columns -/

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

namespace Band
variable (h₀ : Band w G R J)
include h₀


theorem J_box : J*(w.Q/G) = w.L*w.M := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  rw [h₀.step,Stage.Q,Stage.M];field_simp

theorem J_size (ho : o ∈ part w G R) (hu : o.g*m ∈ dyad w.Q) (hm : 0 < m) :
    w.L*w.M ≤ 2*J*m := by
  have hh := mul_le_mul_of_nonneg_left (h₀.bounds ho hu hm).1.le h₀.jp.le
  linarith [h₀.J_box]

theorem J_large (ho : o ∈ part w G R) (hu : o.g*m ∈ dyad w.Q) (hm : 0 < m) :
    w.L^81 ≤ (m:ℝ) := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have he : w.L^82 < w.Q/G := by
    rw [lt_div_iff₀ hG]
    exact (mul_le_mul_of_nonneg_left h₀.g_small (by positivity : 0 ≤ w.L^82)).trans_lt
      ((pow_succ w.L 82).symm.trans_lt ((pow_lt_pow_right₀ (by linarith [w.reserve.large] : 1 < w.L)
        (by decide : 83 < 4799)).trans_le w.q_ge))
  have hh := he.trans (h₀.bounds ho hu hm).1
  have ht := mul_le_mul_of_nonneg_right (by linarith [w.reserve.large] : 2 ≤ w.L)
    (show 0 ≤ w.L^81 by positivity)
  linarith

theorem t_size (ho : o ∈ part w G R) : |(o.t:ℝ)| ≤ 4*o.s := by
  have h := (mem_part.mp ho).1
  linarith [(h₀.bounds ho h.q h.sp).1,(h₀.bounds ho h.q' h.tp).2]

theorem offset_size (ho : o ∈ part w G R) :
    |(o.j w:ℝ)| ≤ 1024*(R+J) := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  obtain ⟨h,_,_,_,hr⟩ := mem_part.mp ho
  have ht : 0 < (o.t:ℝ) := by exact_mod_cast h.tp
  have hu : |(o.u w:ℝ)| ≤ o.t := by
    rw [abs_of_pos (by exact_mod_cast h.u_bounds.1 : 0 < (o.u w:ℝ))]
    exact_mod_cast h.u_bounds.2
  have hb : |(o.b w:ℝ)| ≤ 512*w.L*w.M := by
    rw [abs_of_pos (by exact_mod_cast h.bp : 0 < (o.b w:ℝ))];exact h.band.2
  have he : (o.j w:ℝ)*o.t = o.b w - (o.r:ℝ)*o.u w := by simp [Row.b]
  apply le_of_mul_le_mul_right _ ht
  rw [← abs_of_pos ht,← abs_mul,he,abs_of_pos ht]
  refine (abs_sub ..).trans ?_
  rw [abs_mul]
  linarith [mul_le_mul hr.le hu (abs_nonneg _) (by positivity),
    h₀.J_size ho h.q' h.tp,mul_pos hR ht]

theorem shift_size (ho : o ∈ part w G R) :
    |((o.k w-o.j w:ℤ):ℝ)| ≤ 1280*J := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have h := (mem_part.mp ho).1
  have ht : 0 < (o.t:ℝ) := by exact_mod_cast h.tp
  have hy : |(o.y:ℝ)| ≤ 2*w.M := by
    rw [abs_of_pos (by exact_mod_cast h.yp : 0 < (o.y:ℝ))];exact (mem_dyad.mp h.y).2
  have hb : |(o.b w:ℝ)| ≤ 512*w.L*w.M := by
    rw [abs_of_pos (by exact_mod_cast h.bp : 0 < (o.b w:ℝ))];exact h.band.2
  have he : (o.k w-o.j w)*o.t = o.p*o.y-o.b w := by linarith [h.exit_eq]
  apply le_of_mul_le_mul_right _ ht
  rw [← abs_of_pos ht,← abs_mul,← Int.cast_mul,he,Int.cast_sub,Int.cast_mul,abs_of_pos ht]
  refine (abs_sub ..).trans ?_
  rw [abs_mul]
  linarith [mul_le_mul (Stage.pool_le h.p) hy (abs_nonneg _) (by positivity),
    h₀.J_size ho h.q' h.tp]

theorem lm_size (ho : o ∈ part w G R) :
    |((o.l*o.m:ℤ):ℝ)| ≤ 256*J*o.s := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have h := (mem_part.mp ho).1
  have hy : |(o.m:ℝ)| ≤ 2*w.M := by
    rw [abs_of_pos (by exact_mod_cast h.mp : 0 < (o.m:ℝ))];exact (mem_dyad.mp h.m).2
  rw [Int.cast_mul,abs_mul]
  linarith [mul_le_mul (Stage.pool_le h.l) hy (abs_nonneg _) (by positivity),
    h₀.J_size ho h.q h.sp]

end Band

end
end
end Collisions.Bilinear
