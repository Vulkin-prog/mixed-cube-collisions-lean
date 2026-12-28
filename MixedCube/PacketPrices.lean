module

public import MixedCube.PacketEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # The two prices before summing over contents and minors -/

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


def baseCost (w : Stage) (G : ℝ) := G*w.L^4*w.S^4
def allCost (w : Stage) (G : ℝ) := w.x^1200*w.A^6*baseCost w G^2*w.Y^2/w.L^10
def activeCost (w : Stage) (G : ℝ) := w.x^1200*w.A^12*baseCost w G^2*w.M^2/w.L^7
def combined (w : Stage) (G : ℝ) (d : ℤ) :=
  |(d:ℝ)| * allCost w G + |(d:ℝ)|⁻¹ * activeCost w G

namespace Band
variable (h₀ : Band w G R J)
include h₀

theorem prices : 0 ≤ allCost w G ∧ 0 ≤ activeCost w G := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  unfold allCost activeCost
  constructor <;> positivity

theorem combined_nn (d : ℤ) : 0 ≤ combined w G d :=
  add_nonneg (mul_nonneg (abs_nonneg _) h₀.prices.1)
    (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) h₀.prices.2)

theorem slope_cost : 1+J/R ≤ w.x^6*w.A^3 := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hh := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (n := 5) w.xone) (one_le_pow₀ (n := 3) w.aone)
  linarith [h₀.slope,mul_le_mul_of_nonneg_right (by linarith [w.large] : 2 ≤ w.x)
    (by positivity : 0 ≤ w.x^5*w.A^3)]

theorem volume_cost :
    Column.volume G R J ≤ w.x^10*w.A^3*baseCost w G := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  unfold Column.volume baseCost
  rw [mul_assoc G,← mul_pow]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    h₀.step_bound 2) hG.le) h₀.slope_cost (by positivity) (by positivity)).trans_eq (by ring)

theorem all_price :
    78732*w.x^7*w.x*w.L^3*Column.volume G R J ≤
      w.x^19*w.A^3*w.L^3*baseCost w G := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hp : 0 ≤ Column.volume G R J := by unfold Column.volume;positivity
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith [w.large] : 78732 ≤ w.x)
      (by positivity : 0 ≤ w.x^7)) w.xp.le) (by positivity : 0 ≤ w.L^3))
      h₀.volume_cost hp (by positivity)).trans_eq (by ring)

theorem active_price (c : ℕ) (d : ℤ) :
    testBound w.x w.x G R J c d ≤
      w.x^27*w.A^6*baseCost w G*c/|(d:ℝ)| := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hp : 0 ≤ Column.volume G R J := by unfold Column.volume;positivity
  rw [testBound,Int.cast_natCast]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (abs_nonneg _)
  have he : 22032*w.x^6*w.x^4 ≤ w.x*w.x^6*w.x^4 := by
    gcongr;linarith [w.large]
  exact (mul_le_mul (mul_le_mul he h₀.volume_cost hp (by positivity))
    h₀.slope_cost (by positivity) (by unfold baseCost;positivity)).trans_eq (by ring)

end Band

end
end
end Collisions.Bilinear
