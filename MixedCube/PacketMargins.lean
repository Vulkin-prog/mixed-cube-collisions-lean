module

public import MixedCube.SumMinors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # The two exponent inequalities after summation -/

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

variable {v₀ : (ZMod M₀)ˣ} {τ : Residue M₀} {E₀ : Finset (Residue M₀)}

variable {Q₁ Q₂ : Quad p₀} {i i₁₀ : Fin 4} {e₁₀ : Equiv.Perm (Fin 4)}

variable {Γ Γ₁ Γ₂ : Finset Gate} {gate₀ : Gate} {F₂₀ : Tube}
  {P₁ P₂ P₃ : Point → Point → Prop} {b₅ b₆ b₇ : ℕ}

variable {allE : (Pattern × Pattern) → ℕ} {E₁ : ∀ i, Finset (Residue (allE i))} {I₆ : Finset ℤ}
    {s₁₀ s₁₁ : Finset Packet}


theorem Stage.eight (w : Stage) : w.x^1212*w.S^4*w.T^4*w.A^28 ≤ w.L^4 := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity)
    (w.margin (by decide : 305 ≤ 100000) (by decide : 7 ≤ 23)) 4)
  calc
    _ ≤ w.x^1212*(w.x*w.P)^4*(w.x*w.P)^4*w.A^28 := by
      gcongr
      · exact w.sHi
      · exact w.tHi
    _ = _ := by ring

namespace Band
variable (h₀ : Band w G R J)
include h₀

theorem all_margin :
    w.x*16*(3*(w.x^3*w.L*w.S^2)^2*allCost w G) ≤ w.A₀ G / w.A^16 := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have he : 48*w.x^1207*w.S^6*w.T^4*w.A^22 ≤ w.L^5 := by
    refine le_trans ?_ (w.joint_margin (by decide : 1208 ≤ 99990)
      (by decide : 22 ≤ 110) (by decide : 6 ≤ 10))
    rw [pow_succ' w.x 1207]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith [w.large] : 48 ≤ w.x) (by positivity : 0 ≤ w.x^1207))
        (by positivity : 0 ≤ w.S^6)) (by positivity : 0 ≤ w.T^4)) (by positivity)
  unfold allCost baseCost Stage.A₀
  field_simp
  linarith

theorem active_margin :
    w.x*16*(2*w.x^10*activeCost w G) ≤ w.A₀ G / w.A^16 := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have he : 32*w.x^1211*w.S^4*w.T^4*w.A^28 ≤ w.L^4 := by
    refine le_trans ?_ w.eight
    rw [pow_succ' w.x 1211]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith [w.large] : 32 ≤ w.x) (by positivity : 0 ≤ w.x^1211))
        (by positivity : 0 ≤ w.S^4)) (by positivity : 0 ≤ w.T^4)) (by positivity)
  unfold activeCost baseCost Stage.A₀ Stage.M
  field_simp
  linarith

theorem third_gain [Fact p₀.Prime] (h₇ : Uniform w p₀ F) (hb : Budget (w.Y^2) w.x) :
    ‖∑ z ∈ thirdPairs w G R, cost F z‖ ≤ 3*(w.A₀ G / w.A^16) := by
  have he := h₀.collected h₇
  rw [mul_add] at he
  exact (h₀.repeats_deleted hb h₇.control).trans (by
    linarith [he.trans (add_le_add h₀.all_margin h₀.active_margin)])

end Band

end
end
end Collisions.Bilinear
