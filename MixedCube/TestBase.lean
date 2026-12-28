module

public import MixedCube.AllLifts
public import KloostermanComplements.IndependentBox
public import KloostermanComplements.BandSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Evaluation on integer intervals and character components -/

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

def onSet (I : Finset ℕ) (u : ℕ → ℂ) : Test := test I id u

theorem onSet_apply (g : ℕ → ℂ) : onSet I u g = ∑ n ∈ I, u n*g n := rfl

def point (P : Test) (c : ℕ) (χ : DC q) :=
  (q.totient:ℂ)⁻¹ * P (fun n => zeta c n χ)

theorem sum_point (P : Test) (c : ℕ) (J : Finset (DC q)) :
    ∑ χ ∈ J, point P c χ =
      P (fun n => (q.totient:ℂ)⁻¹ * ∑ χ ∈ J, zeta c n χ) := by
  have he : (fun n => (q.totient:ℂ)⁻¹ * ∑ χ ∈ J, zeta c n χ) =
      (q.totient:ℂ)⁻¹ • ∑ χ ∈ J, fun n => zeta c n χ := by
    funext;rw [Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
  rw [he,map_smul,map_sum,smul_eq_mul,mul_sum]
  rfl

end
end
end Collisions.Progressions
