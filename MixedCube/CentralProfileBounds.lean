module

public import MixedCube.CentralProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Quantitative size checks before inserting the central estimate -/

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


namespace Middle
variable (h₁ : Middle X ε δ ω M N t₁) (hr : Inner X ε θ ω W Q)
  (h₂ : CentralPlan θ δ ρ ω)
include h₁ hr h₂

theorem volume :
    X ≤ X^allowance ρ * (M*N) ∧ M*N ≤ X^allowance ρ * X := by
  have hp := hr.xp
  have h := h₁.m.mul h₁.n hp
  have he := hr.height
  have ha := h₂.budget
  have hi := hr.pos
  have hv : Between X X 1 1 := ⟨(Real.rpow_one _).le,hr.unit⟩
  exact ⟨hr.high hr.unit ((Between.id hp (allowance ρ)).mul h hp).low (by linarith),
    hr.high h.high ((Between.id hp (allowance ρ)).mul hv hp).low (by linarith)⟩

theorem scales :
    X^(1/2:ℝ) ≤ X^allowance ρ * M ∧
    M ≤ X^allowance ρ * X^(1/2*(1+ρ/4800)) := by
  have he := hr.height
  have ha := h₂.budget
  have hi := hr.pos
  rw [← Real.rpow_add hr.xp (allowance ρ) (1/2*(1+ρ/4800))]
  exact ⟨hr.toAmbient.low ((Between.id hr.xp (allowance ρ)).mul h₁.m hr.xp).low
    (by linarith [h₁.left]),(h₁.m.high.weaken hr.one (by linarith [h₁.right,h₂.width])).le⟩

theorem target (hs : Small (X^ω) a b₀) :
    a ≠ 0 ∧ |(a:ℝ)| ≤ X^allowance ρ * (M*N) := by
  refine ⟨hs.1,le_trans ?_ (h₁.volume hr h₂).1⟩
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact hs.2.1.trans (hr.top (hr.pow ω) (by linarith [hr.smallHeight]))

omit h₁ in
theorem modulus :
    X^(1/2*(1-(1-2*ρ)/460800)) ≤ Q ∧ Q ≤ X^allowance ρ * X^(1/2*(1+ρ/4800)) := by
  rw [← Real.rpow_add hr.xp]
  exact ⟨hr.toAmbient.low hr.qmin h₂.qmin,hr.qlevel.trans
    (hr.order (by linarith [h₂.width,h₂.gap,hr.height,hr.pos,h₂.budget]))⟩

omit h₁ in
theorem saved :
    (X^allowance ρ)^5 * X^(1/2*(2-(1-2*ρ)/240000)) ≤ X^(1-12*ω) := by
  refine ((((hr.pow (allowance ρ)).nat 5 hr.xp).mul (hr.pow _) hr.xp).weaken hr.one ?_).le
  push_cast
  unfold allowance
  linarith [h₂.upper,h₂.height]

end Middle

end
end
end Collisions.Progressions
