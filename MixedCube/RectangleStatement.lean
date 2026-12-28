module

public import MixedCube.MildSide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The statement at comparable scales, for any fixed number of variables -/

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


/-- The factor 14 is replaced by any fixed upper bound j.
B controls comparability, and C and k control each weight. -/
def Rectangular (η : ℝ) :=
  ∃ ξ : ℝ, 0 < ξ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ξ →
    ∃ ω σ : ℝ, 0 < ω ∧ 0 < σ ∧
      ∀ (j : ℕ) (B C : ℝ) (k : ℕ), 1 ≤ B →
        ∀ᶠ X : ℝ in atTop, ∀ Y Q W : ℝ, X ≤ B*Y → Y ≤ B*X →
          0 < Q → Q ≤ X^(1/2+η) → X^ν ≤ W → W ≤ X^(2*ν) →
          ∀ p : List Side, p.length ≤ j → DivisorBox Y C k p →
            cost (productTest p) (X^ω) W Q ≤ X^(1-σ)

theorem Uniformity.rectangular (hu : Uniformity) (he : 0 < η) (he' : η < 1/19200) :
    Rectangular η := by
  obtain ⟨μ,ξ,hm,hm',hξ,h⟩ := hu η he he'
  refine ⟨ξ,hξ,?_⟩
  intro ν hn hn'
  obtain ⟨ω,ho,_,h⟩ := h ν hn hn'
  refine ⟨ω/2,ω/10,by positivity,by positivity,?_⟩
  intro j B C k hb
  obtain ⟨z,hz,h⟩ := h j
  obtain ⟨A,hA⟩ := eventually_atTop.1 (box_mild hz C k)
  filter_upwards [h,eventually_ge_atTop B,
    eventually_rpow_dominates B (show 1-μ < 1 by linarith),
    eventually_rpow_dominates B (show 1-ω/5 < 1-ω/10 by linarith),
    (tendsto_rpow_atTop (by linarith : 0 < 1-μ)).eventually (eventually_ge_atTop A)]
    with X hx hB h₁ h₂ h₃ Y Q W hl hr hq hQ hw hW p hp hh
  have hX : 0 < X := by linarith
  rw [Real.rpow_one] at h₁
  have he : X^(1-μ) ≤ Y := le_of_mul_le_mul_left (h₁.trans hl) (by linarith : 0 < B)
  have he' : Y ≤ X^2 := hr.trans (by nlinarith)
  refine (hx Y he he' Q W hq hQ hw hW p hp (hA Y (h₃.trans he) p hh)).trans ?_
  rw [Real.rpow_sub hX,Real.rpow_one,← mul_div_assoc] at h₂
  exact (div_le_div_of_nonneg_right hr (by positivity)).trans h₂

end
end
end Collisions.Progressions
