module

public import MixedCube.UniformBoxes
public import MixedCube.ThreeInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # From the two dispersion estimates to a uniform asymptotic rectangle bound -/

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


theorem supplies_eventually (hd : Dispersions) (h : Chosen θ δ ρ ξ μ ν ω ε)
    (hz : 0 < z₁) (hz' : z₁ ≤ ε) : ∀ᶠ X : ℝ in atTop, Supplies X ε θ δ ρ ξ ω z₁ := by
  filter_upwards [ambient_eventually h.pos h.eps,ambient_eventually hz (hz'.trans h.eps),
    prepared h.top h.half,compares_eventually h.pos,
    hd ε θ δ ξ ω h.positive h.max h.step h.delta h.plan h.pos h.loss]
    with X hx hx' hy hc hh
  exact ⟨hx,hx',hy,hc,hh⟩

theorem uniform_reduction (hd : Dispersions) : Uniformity := by
  intro η he he'
  obtain ⟨θ,δ,ρ,ξ,μ,h,hη⟩ := choose_margins he he'
  refine ⟨μ,ξ/4,h.shift,h.short,by linarith [h.small],?_⟩
  intro ν hn hn'
  obtain ⟨ω,ε,h⟩ := h.choose hn (by linarith)
  refine ⟨ω,h.height,by linarith [h.tiny,h.dispersion],?_⟩
  intro k
  let z := ε/(2*(k:ℝ)+1)
  have he := h.pos
  have hz : 0 < z := by unfold z;positivity
  have hc : z*(2*(k:ℝ)+1) = ε := by unfold z;field_simp
  have hz' : z ≤ ε := by nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  obtain ⟨A,hA⟩ := eventually_atTop.1 (supplies_eventually hd h hz hz')
  refine ⟨z,hz,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by linarith [h.short] : 0 < 1-μ)).eventually
      (eventually_ge_atTop A)] with X hx h'
  exact uniform_of_supplies h hη hz (by linarith) hx fun _ hy => hA _ (h'.trans hy)

end
end
end Collisions.Progressions
