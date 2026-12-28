module

public import MixedCube.PowerMargins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Uniformity in the number of variables, threshold and dyadic modulus -/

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


/-- The second scale is the product of the nominal lengths, which can be below X. -/
def Uniform (X η μ ν ω z : ℝ) (k : ℕ) :=
  ∀ Y : ℝ, X^(1-μ) ≤ Y → Y ≤ X^2 →
    ∀ Q W : ℝ, 0 < Q → Q ≤ X^(1/2+η) → X^ν ≤ W → W ≤ X^(2*ν) →
      ∀ p : List Side, p.length ≤ k → Rectangle Y z p →
        cost (productTest p) (X^(ω/2)) W Q ≤ Y / X^(ω/5)

def Uniformity :=
  ∀ η : ℝ, 0 < η → η < 1/19200 →
    ∃ μ ξ : ℝ, 0 < μ ∧ μ ≤ 1/4 ∧ 0 < ξ ∧
      ∀ ν : ℝ, 0 < ν → ν ≤ ξ →
        ∃ ω : ℝ, 0 < ω ∧ ω ≤ 1/10^7 ∧ ∀ k : ℕ, ∃ z : ℝ, 0 < z ∧
          ∀ᶠ X : ℝ in atTop, Uniform X η μ ν ω z k

def Supplies (X ε θ δ ρ ξ ω z : ℝ) :=
  Ambient X ε ∧ Ambient X z ∧ Prepared X ρ ∧ Compares X ε ∧
    ShortEstimate X ε θ ω ξ ∧ AboveEstimate X ε θ ω δ ξ

theorem uniform_of_supplies (h : Chosen θ δ ρ ξ μ ν ω ε)
    (hη : 1/2+η ≤ (1-μ)*(1/2+θ)) (hz : 0 < z₁)
    (hk : 2*(k:ℝ)*z₁ ≤ ε) (hx : 1 ≤ X)
    (h₀ : ∀ Y, X^(1-μ) ≤ Y → Supplies Y ε θ δ ρ ξ ω z₁) :
    Uniform X η μ ν ω z₁ k := by
  intro Y hl hr Q W hq hQ hw hW p hp hr'
  obtain ⟨he,hz',hy,hc,h₁,h₂⟩ := h₀ Y hl
  have hh := hr'.packed hz' (by linarith [h.eps]) ((show 2*(p.length:ℝ)*z₁ ≤ 2*k*z₁ by
    gcongr).trans hk)
  have hs := h.zone he hq (h.shift_q hη hx hl hQ) (h.shift_low hx hr he.xp.le hw)
  exact (cost_mono (h.shift_height hx hl)).trans
    ((finite_boxes hh hs h.central_plan hy hc (by linarith [h.tiny])
      (h.shift_high hx hl hW) h₁ h₂).trans (h.shift_saving hx hl))

end
end
end Collisions.Progressions
