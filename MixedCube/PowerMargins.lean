module

public import MixedCube.ParameterOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Passing between total product and external reference size -/

namespace Collisions.Progressions
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto denom den_pos den_dvd ray ch recPhase l2 Ksum
  freeMax highSet)
open FreeNumerator.Conduct (pool mem_pool project coef mem_pos complete chiDelta zeta)
open DirichletCharacter

variable {ι κ : Type*} {p q c d b₀ l₀ m₀ n₀ t₀ j k l r i w z f m n h D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ : ℝ} {a b e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {F₀ G₀ : ZMod p → ℂ} {s : Finset ι} {v₁ v₂ : ι → ℂ}

open Complements.Central
variable {b₁ d₁ t x₀ a₀ e₀ : ℕ} {x y : ℝ} {S₀ : Finset ℤ}
    {f₁ f₂ : ℕ → ℂ} {χ₁ χ₂ : DC d} {ψ₁ ψ₂ : DC m}

variable {P P' : Test} {v₀ : ℕ → ℕ} {u₀ : ι → ℕ}

variable {M₀ N₀ R₀ R₁ Y₀ Z₀ ξ₀ β₀ α₀ γ γ₀ : ℝ} {P₁ P₂ P₃ : Test}
  {t₁ t₂ t₃ z₁ z₂ ν μ ξ₁ σ ω ζ τ θ₀ ρ₀ s₁ s₂ : ℝ}

variable {r₁ r₂ r₃ r₄ r₅ r₆ : Side} {p p' p₁ p₂ p₃ p₄ p₀ p₅ : List Side}
    {k₀ l₁ : ℕ} {s₀ : ℝ}


namespace Chosen
variable (h₀ : Chosen θ δ ρ ξ μ ν ω ε)
include h₀

theorem max : θ < 1/19200 := by linarith [h₀.step,h₀.width,h₀.half]
theorem delta : δ < 1/19200 := by linarith [h₀.width,h₀.half]
theorem top : 0 < ρ := by linarith [h₀.positive,h₀.step,h₀.width]
theorem eps : ε ≤ 1/10^6 := by linarith [h₀.loss,h₀.dispersion,h₀.tiny]
theorem central_plan : CentralPlan θ δ ρ ω :=
  ⟨h₀.top,h₀.half,h₀.step,h₀.width,h₀.central⟩
theorem plan : DispersionPlan θ δ ξ ω :=
  ⟨h₀.small,h₀.tiny,h₀.gap,h₀.dispersion⟩

theorem zone (hx : Ambient X ε) (hq : 0 < Q) (hQ : Q ≤ X^(1/2+θ)) (hw : X^(30*ω) ≤ W) :
    Zone X ε θ ω W Q :=
  ⟨hx,by linarith [h₀.loss,h₀.pos],by linarith [h₀.dispersion,h₀.tiny],
    by linarith [h₀.max],hq,hQ,hw⟩

theorem shift_q (hη : 1/2+η ≤ (1-μ)*(1/2+θ)) (hx : 1 ≤ X) (hl : X^(1-μ) ≤ Y)
    (hQ : Q ≤ X^(1/2+η)) : Q ≤ Y^(1/2+θ) :=
  hQ.trans ((Real.rpow_le_rpow_of_exponent_le hx hη).trans
    (below_power hl (by linarith [h₀.positive]) (zero_lt_one.trans_le hx)))

theorem shift_high (hx : 1 ≤ X) (hl : X^(1-μ) ≤ Y) (hw : W ≤ X^(2*ν)) :
    W ≤ Y^ξ := by
  refine hw.trans ((Real.rpow_le_rpow_of_exponent_le hx ?_).trans
    (below_power hl h₀.small.le (zero_lt_one.trans_le hx)))
  nlinarith [h₀.smallCut,h₀.short,h₀.small]

theorem shift_low (hx : 1 ≤ X) (hy : Y ≤ X^2) (hy' : 0 ≤ Y) (hw : X^ν ≤ W) :
    Y^(30*ω) ≤ W := by
  have hh := Real.rpow_le_rpow hy' hy (by linarith [h₀.height] : 0 ≤ 30*ω)
  rw [← Real.rpow_natCast_mul (zero_le_one.trans hx)] at hh
  exact hh.trans ((Real.rpow_le_rpow_of_exponent_le hx
    (by push_cast;linarith [h₀.height,h₀.lowerCut])).trans hw)

theorem shift_height (hx : 1 ≤ X) (hl : X^(1-μ) ≤ Y) : X^(ω/2) ≤ Y^ω :=
  (Real.rpow_le_rpow_of_exponent_le hx (by nlinarith [h₀.height,h₀.short] :
    ω/2 ≤ (1-μ)*ω)).trans (below_power hl h₀.height.le (zero_lt_one.trans_le hx))

theorem shift_saving (hx : 1 ≤ X) (hl : X^(1-μ) ≤ Y) :
    Y^(1-ω/3) ≤ Y/X^(ω/5) := by
  have hp := zero_lt_one.trans_le hx
  have hy : 0 < Y := (Real.rpow_pos_of_pos hp _).trans_le hl
  rw [Real.rpow_sub hy,Real.rpow_one]
  exact div_le_div_of_nonneg_left hy.le (by positivity)
    ((Real.rpow_le_rpow_of_exponent_le hx (by nlinarith [h₀.height,h₀.short] :
      ω/5 ≤ (1-μ)*(ω/3))).trans (below_power hl (by linarith [h₀.height]) hp))

end Chosen

end
end
end Collisions.Progressions
