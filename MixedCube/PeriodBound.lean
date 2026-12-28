module

public import MixedCube.PacketPeriod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # The uniform period bound at exponent 98 -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column Determinant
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

variable {v₄ v₅ v₆ : Values} {b₃ b₄ : Bool} {η₁ η₂ η₃ : Bool × Bool}
    {π₄ π₅ : Pattern × Pattern} {I₄ I₅ : Finset (Pattern × Pattern)} {z₉ z₁₀ : Point × Point}

variable {θ θ₁ θ₂ : Packet} {σ₀ σ₁ : (Bool × Bool) × (Bool × Bool)} {x y : Point}
    {B₁ B₂ : Finset (Point × Point)}

variable {φ φ₁ φ₂ : (ℕ × ℕ) × (ℕ × ℕ)} {f₁ f₂ : ℕ × ℕ}
    {d₁ d₂ d₃ d₄ : ℕ}

variable {M₀ : ℕ} {S₀ T₀ : Point → Point → Prop} {W₀ : Point → Point → ℂ}
  {α β : Point} {a₁ a₂ a₃ a₄ : ℤ}


theorem seen.stretch_bound (h₁ : seen w G R d π₁) (h₀ : Band w G R J)
    (hf : brief w f₁) : |(stretch π₁ f₁:ℝ)| ≤ w.x^7*w.L^44*(G*R)^2 := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  rw [stretch,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
    abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
  refine (mul_le_mul (mul_le_mul (h₁.kernel_bound h₀) hf.1 (by positivity)
    (by positivity)) hf.2 (by positivity) (by positivity)).trans ?_
  refine le_trans (le_mul_of_one_le_right (by positivity) h₀.gone) ?_
  exact le_of_eq (by ring)

theorem Stage.joint_margin (w : Stage) {i j k : ℕ} (hi : i ≤ 99990) (hj : j ≤ 110)
    (hk : k ≤ 10) :
    w.x^i*w.S^k*w.T^(10-k)*w.A^j ≤ w.L^5 := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity)
    (w.margin (by decide : 100000 ≤ 100000) (by decide : 22 ≤ 23)) 5)
  calc
    _ ≤ w.x^i*(w.x*w.P)^k*(w.x*w.P)^(10-k)*w.A^110 := by
      gcongr
      · exact w.sHi
      · exact w.tHi
      · exact w.aone
    _ = w.x^(i+10)*w.P^10*w.A^110 := by
      rw [mul_assoc (w.x^i),← pow_add,Nat.add_sub_of_le hk,pow_add,mul_pow];ring
    _ ≤ w.x^500000*w.P^10*w.A^110 := by
      gcongr
      · exact w.xone
      omega
    _ = _ := by ring

theorem Present.period_bound (h₃ : Present w G R θ) (h₀ : Band w G R J)
    (hf : shortList w φ) : (period θ φ:ℝ) ≤ w.L^98 := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  rw [period,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,
    Int.cast_mul,Int.cast_mul,abs_mul,abs_mul]
  have hi := h₃.left.stretch_bound h₀ hf.1
  have hj := h₃.right.stretch_bound h₀ hf.2
  have hz : w.x^7*w.L^44*(G*R)^2 ≤ w.x^7*w.L^44*(w.x^2*w.L*w.S*w.T)^2 := by
    gcongr _ * ?_ ^ 2;exact h₀.grow
  refine (mul_le_mul (mul_le_mul (h₃.d_upper h₀) (hi.trans hz) (abs_nonneg _)
    (by positivity)) (hj.trans hz) (abs_nonneg _) (by positivity)).trans ?_
  have he := w.joint_margin (by decide : 25 ≤ 99990) (by decide : 0 ≤ 110)
    (by decide : 6 ≤ 10)
  refine le_trans ?_ (show w.x^25*w.S^6*w.T^4*w.L^93 ≤ w.L^98 by
    simpa only [pow_zero,mul_one,← pow_add] using
      mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ w.L^93))
  exact le_of_eq (by ring)

end
end
end Collisions.Bilinear
