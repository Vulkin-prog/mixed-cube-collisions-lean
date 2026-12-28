module

public import MixedCube.ThreeProfile
public import MixedCube.ThreeFree
public import MixedCube.DyadicGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The three-interval alternative without restrictions on the largest exponent -/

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


theorem three_group {I₁ I₂ I₃ : Finset ℕ}
    (h : Zone X ε θ ω W Q) (hc : Compares X ε)
    (hi : Segment (X^t₁) I₁) (hj : Segment (X^t₂) I₂) (hk : Segment (X^t₃) I₃)
    (ht : t₁+t₂+t₃ ≤ 1) (ht' : α ≤ 3/10000) (hs : GroupAt P X ε α) :
    cost (tripleFree P I₁ I₂ I₃) (X^ω) W Q ≤ X^(1-ω/3) := by
  have hp := h.xp
  obtain ⟨C,hC,hc,hcmp⟩ := hc
  obtain ⟨B,hB,hb,hQ,hb'⟩ := three_scale h
  obtain ⟨l₁,u₁,rfl,hu₁⟩ := segment_bounds (by positivity) hi
  obtain ⟨l₂,u₂,rfl,hu₂⟩ := segment_bounds (by positivity) hj
  obtain ⟨l₃,u₃,rfl,hu₃⟩ := segment_bounds (by positivity) hk
  obtain ⟨I,G,rfl,hi',hg⟩ := hs.weights.card (by positivity)
  have he : u₁*u₂*u₃ ≤ B := by
    refine Nat.cast_le (α:=ℝ) |>.mp ?_
    push_cast
    refine le_trans (b:=2*X^t₁*(2*X^t₂)*(2*X^t₃)) (by gcongr) ?_
    have hl := h.top (((h.pow t₁).mul (h.pow t₂) hp).mul (h.pow t₃) hp) ht
    linarith [mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 8)]
  have hw := (Real.one_le_rpow h.one (by linarith [h.positive] : 0 ≤ 30*ω)).trans h.low
  exact ((tripleFree_all hcmp hC.le hB h.qpos.le hQ he (by positivity) hg l₁ l₂ l₃ hw
    (h.tau_box h.qpos.le h.max)).cost _).trans (three_loss h hC hc hb' (by positivity)
      (hi'.trans (h.order (by linarith [h.small]))))

end
end
end Collisions.Progressions
