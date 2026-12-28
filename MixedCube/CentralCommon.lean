module

public import MixedCube.CentralUntwisted
public import MixedCube.Dilation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Inserting the denominator into one of the central factors -/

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

open Collisions.Bilinear Collisions.Projection
variable {M₀ N₀ R₀ R₁ Y₀ Z₀ ξ₀ β₀ α₀ γ γ₀ : ℝ} {P₁ P₂ P₃ : Test}


def triangular (U V N : ℝ) (u v G : ℕ → ℂ) :=
  combine (pair U V u v) (onSet (box N) G)

theorem triple_test (a : ℤ) (W Q U V N : ℝ) (u v G : ℕ → ℂ) :
    (∑ q ∈ moduli a Q, ‖error (triangular U V N u v G) W q (target a q)‖) =
      triple a W Q U V N u v G := by
  rw [triple,triangular,← combine_onSet_comm]
  refine sum_congr rfl fun q _ => congrArg norm ?_
  simp only [error,combine_apply,onSet_apply,pair_apply,mul_sum,← mul_assoc]
  refine sum_congr rfl fun n _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_assoc n,mul_comm n]

theorem central_common (h : Frame ρ Y Z (b₀*(U*V)) N Q) (hb : 0 < b₀)
    (hp : 0 ≤ U) (hU : (b₀*(U*V))^(2/15:ℝ) ≤ b₀*U) (hV : (b₀*(U*V))^(2/15:ℝ) ≤ V)
    (hu : Point U Z u) (hv : Point V Z v) (hg : Point N Z G)
    (ha : Target Z (b₀*(U*V)) N a) :
    ∑ q ∈ box Q, common (triangular U V N u v G) a b₀ (low (b₀*(U*V))) q ≤
      Z^5*saved ρ Y := by
  have he : dilate b₀ (triangular U V N u v G) =
      triangular (b₀*U) V N (displaced b₀ u) v G := by
    rw [triangular,triangular,pair,pair,dilate_left,dilate_left,displaced_apply hb hp]
  refine (common_dilate ..).trans ?_
  rw [he,triple_test]
  exact h.trilinear hU hV (mul_assoc ..) (displaced_point hb hp h.zp.le hu) hv hg ha

end
end
end Collisions.Progressions
