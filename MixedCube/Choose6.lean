module

public import MixedCube.WideSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Six remaining intervals with the three largest on one side -/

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

theorem choose_6 (ht : totalPower (p++[r₁,r₂,r₃,r₄,r₅,r₆]) = 1)
    (hp : 0 ≤ totalPower p) (hm : Major [r₁,r₂,r₃,r₄,r₅,r₆])
    (ho : Ordered [r₁,r₂,r₃,r₄,r₅,r₆]) :
    Split (p++[r₁,r₂,r₃,r₄,r₅,r₆]) := by
  simp only [power_append,power_cons,power_nil,add_zero] at ht
  simp [Major,Ordered,List.pairwise_cons] at hm ho
  refine direct_split (p₁:=p++[r₁,r₂]) (p₂:=[r₄,r₅,r₆]) (r₁:=r₃) ?_ ?_ ?_ ?_ ?_
  · simp
  all_goals try simp only [power_append,power_cons,power_nil,add_zero]
  all_goals linarith

end
end
end Collisions.Progressions
