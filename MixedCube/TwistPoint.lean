module

public import MixedCube.DyadicGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Preservation of all pointwise bounds by the lifting characters -/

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


def through (χ : DC d) (u : ℕ → ℂ) := u * fun n : ℕ => χ n

theorem twist_onSet (I : Finset ℕ) (u : ℕ → ℂ) (χ : DC d) :
    twisted (onSet I u) χ = onSet I (through χ u) := onSet_weight I u _

theorem twist_pair (M N : ℝ) (u v : ℕ → ℂ) (χ : DC d) :
    twisted (pair M N u v) χ = pair M N (through χ u) (through χ v) := by
  rw [pair,combine_twist,twist_onSet,twist_onSet,pair]

theorem through_point (h : Point M A u) (χ : DC d) : Point M A (through χ u) := by
  intro i hi
  rw [through,Pi.mul_apply,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans (h i hi)

theorem triple_balanced (hx : Ambient X ε) (hU : Near X ε t₁ U) (hV : Near X ε t₂ V)
    (hN : Near X ε (1-(t₁+t₂)) N) (hl : 1/5000 ≤ t₁+t₂) (hr : t₁+t₂ ≤ 1-1/5000)
    (hu : Point U (X^ε) u) (hv : Point V (X^ε) v) (hg : Point N (X^ε) G) :
    Balanced (combine (pair U V u v) (onSet (box N) G)) X ε :=
  ⟨_,_,t₁+t₂,rfl,hl,hr,hU.join hV hx (by linarith) hu hv,hN.chunk hx hg⟩

end
end
end Collisions.Progressions
