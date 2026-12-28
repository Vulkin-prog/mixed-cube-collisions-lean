module

public import MixedCube.RootScale
public import MixedCube.BoxTransfer
public import MixedCube.TwistPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The entire central alternative of Proposition 14.1 -/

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

open Collisions.Projection (Frame low saved Ready loss ready)
open Collisions.Bilinear (Target Sizes below radius improved)


theorem central_dyads (h : Zone X ε θ ω W Q) (h₂ : CentralPlan θ δ ρ ω)
    (hy : Prepared X ρ) (hw : W ≤ X^(1/5000:ℝ))
    (hU : Near X ε t₁ U) (hV : Near X ε t₂ V)
    (hN : Near X ε (1-(t₁+t₂)) N) (hl : 1/2 ≤ t₁+t₂) (hr : t₁+t₂ ≤ 1/2+δ)
    (ht : 16/100 ≤ t₁) (ht' : 16/100 ≤ t₂)
    (hu : Point U (X^ε) u) (hv : Point V (X^ε) v) (hg : Point N (X^ε) G) :
    cost (triangular U V N u v G) (X^ω) W Q ≤ X^(1-ω/2) := by
  have hp := triple_balanced h.toAmbient hU hV hN (by linarith) (by linarith [h₂.delta]) hu hv hg
  refine hp.lift_adjust h ?_
  intro d _ χ a b hs T R hr₀ ht₀
  have hm := hU.middle hV h.toAmbient hN hl hr hs
  have hc := hm.cutoff h.toAmbient h₂ h.smallHeight
  refine ⟨low (b*(U*V)),ht₀.trans (hw.trans hc.low),hc.high.le,?_⟩
  rw [combine_twist,twist_pair,twist_onSet]
  exact hm.estimate hr₀ h₂ hy hs hU hV ht ht'
    (through_point hu χ) (through_point hv χ) (through_point hg χ)

theorem central_groups (h : Zone X ε θ ω W Q) (h₂ : CentralPlan θ δ ρ ω)
    (hy : Prepared X ρ) (hw : W ≤ X^(1/5000:ℝ))
    (p : GroupAt P₁ X ε t₁) (p' : GroupAt P₂ X ε t₂) (p'' : GroupAt P₃ X ε (1-(t₁+t₂)))
    (hl : 1/2 ≤ t₁+t₂) (hr : t₁+t₂ ≤ 1/2+δ) (ht : 16/100 ≤ t₁) (ht' : 16/100 ≤ t₂) :
    cost (combine (combine P₁ P₂) P₃) (X^ω) W Q ≤ X^(1-ω/3) :=
  three_groups h p p' p'' fun _ _ _ _ _ _ hU hV hN hu hv hg =>
    central_dyads h h₂ hy hw hU hV hN hl hr ht ht' hu hv hg

end
end
end Collisions.Progressions
