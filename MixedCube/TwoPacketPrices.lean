module

public import MixedCube.PacketPrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # Cancellation of the squared content and the two powers of the minor -/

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

namespace Band
variable (h₀ : Band w G R J)
include h₀


theorem price_one (d : ℤ)
    (hi : (I₄.card:ℝ) ≤ (78732*w.x^7*w.x*w.L^3*Column.volume G R J)^2) :
    |(d:ℝ)| * w.x^1134*((I₄.card:ℝ)*(w.Y^2/w.L^16)) ≤ |(d:ℝ)| * allCost w G := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hp : 0 ≤ Column.volume G R J := by unfold Column.volume;positivity
  have hh := hi.trans (pow_le_pow_left₀ (by positivity) h₀.all_price _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
    (by positivity : 0 ≤ w.Y^2/w.L^16))
    (by positivity : 0 ≤ |(d:ℝ)| * w.x^1134)).trans ?_
  unfold allCost
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (w.mono (by decide : 1172 ≤ 1200)) (by positivity : 0 ≤ w.A^6))
      (sq_nonneg (baseCost w G))) (sq_nonneg w.Y)) (by positivity)) (abs_nonneg _))
  exact le_of_eq (by field_simp)

theorem price_two (hd : d ≠ 0) (hc : 0 < c₀)
    (hi : H ≤ 4*testBound w.x w.x G R J c₀ d ^ 2) :
    |(d:ℝ)| * w.x^1134*((w.L*w.M/(c₀:ℝ))^2*H/w.L^9) ≤
      |(d:ℝ)|⁻¹ * activeCost w G := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hp : 0 ≤ testBound w.x w.x G R J c₀ d := by
    unfold testBound Column.volume
    rw [Int.cast_natCast];positivity
  have hh := hi.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp
    (h₀.active_price c₀ d) 2) (by norm_num : (0:ℝ) ≤ 4))
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (sq_nonneg (w.L*w.M/(c₀:ℝ))))
    (by positivity : 0 ≤ w.L^9)) (by positivity : 0 ≤ |(d:ℝ)| * w.x^1134)).trans ?_
  have he : 4*w.x^1188 ≤ w.x^1200 := by
    refine le_trans ?_ (w.mono (by decide : 1189 ≤ 1200))
    rw [pow_succ' w.x 1188]
    exact mul_le_mul_of_nonneg_right (by linarith [w.large]) (by positivity)
  unfold activeCost
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      he (by positivity : 0 ≤ w.A^12)) (sq_nonneg (baseCost w G))) (sq_nonneg w.M))
    (by positivity)) (by positivity))
  exact le_of_eq (by field_simp)

end Band

end
end
end Collisions.Bilinear
