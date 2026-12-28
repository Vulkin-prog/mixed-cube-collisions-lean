module

public import MixedCube.RectangleReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Order of the choices and fixed power margins in Section 14 -/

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


def Dispersions :=
  ∀ (ε θ δ ξ ω : ℝ), 0 < θ → θ < 1/19200 → θ < δ → δ < 1/19200 →
    DispersionPlan θ δ ξ ω → 0 < ε → 10^5*ε ≤ ω →
      ∀ᶠ X : ℝ in atTop, ShortEstimate X ε θ ω ξ ∧ AboveEstimate X ε θ ω δ ξ

structure Margins (θ δ ρ ξ μ : ℝ) : Prop where
  positive : 0 < θ
  step : θ < δ
  width : δ < ρ/9600
  half : ρ < 1/2
  small : 0 < ξ
  tiny : ξ ≤ 1/10^10
  gap : 10^5*ξ ≤ δ-θ
  shift : 0 < μ
  short : μ ≤ 1/4

theorem choose_margins (he : 0 < η) (he' : η < 1/19200) :
    ∃ θ δ ρ ξ μ, Margins θ δ ρ ξ μ ∧ 1/2+η ≤ (1-μ)*(1/2+θ) := by
  obtain ⟨θ,hθ,hθ'⟩ := exists_between he'
  obtain ⟨δ,hδ,hδ'⟩ := exists_between hθ'
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between (by linarith : 9600*δ < 1/2)
  let ξ := min (1/10^10) ((δ-θ)/10^5)
  let μ := min (1/4) ((θ-η)/2)
  have ht := he.trans hθ
  have hp := sub_pos.mpr hδ
  have hp' := sub_pos.mpr hθ
  have hi : 0 < ξ := by unfold ξ;positivity
  have hm : 0 < μ := by unfold μ;positivity
  have hμ : μ ≤ (θ-η)/2 := min_le_right ..
  refine ⟨θ,δ,ρ,ξ,μ,⟨ht,hδ,by linarith,hρ',hi,min_le_left ..,?_,hm,min_le_left ..⟩,?_⟩
  · linarith [show ξ ≤ (δ-θ)/10^5 from min_le_right ..]
  nlinarith [mul_le_mul_of_nonneg_left (show 1/2+θ ≤ 1 by linarith) hm.le]

structure Chosen (θ δ ρ ξ μ ν ω ε : ℝ) : Prop extends Margins θ δ ρ ξ μ where
  conductor : 0 < ν
  smallCut : 4*ν ≤ ξ
  height : 0 < ω
  lowerCut : 100*ω ≤ ν
  dispersion : 10^5*ω ≤ ξ
  central : ω ≤ (1-2*ρ)/10^16
  pos : 0 < ε
  loss : 10^5*ε ≤ ω

theorem Margins.choose (h : Margins θ δ ρ ξ μ) (hn : 0 < ν) (hn' : 4*ν ≤ ξ) :
    ∃ ω ε, Chosen θ δ ρ ξ μ ν ω ε := by
  have hp := h.small
  have hh : 0 < 1-2*ρ := by linarith [h.half]
  let ω := min (ν/100) (min (ξ/10^5) ((1-2*ρ)/10^16))
  have ho : 0 < ω := by unfold ω;positivity
  obtain ⟨h₁,h₂,h₃⟩ := (show ω ≤ ν/100 ∧ ω ≤ ξ/10^5 ∧ ω ≤ (1-2*ρ)/10^16 by
    simp only [← le_min_iff];exact le_rfl)
  exact ⟨ω,ω/10^5,h,hn,hn',ho,by linarith,by linarith,h₃,by positivity,by linarith⟩

end
end
end Collisions.Progressions
