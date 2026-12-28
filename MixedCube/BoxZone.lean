module

public import MixedCube.ProductFee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The outer and inner modulus ranges for the final transfer -/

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


structure Zone (X ε θ ω W Q : ℝ) : Prop extends Ambient X ε where
  height : 100*ε ≤ ω
  smallHeight : ω ≤ 1/10^7
  level : θ ≤ 1/10000
  qpos : 0 < Q
  qlevel : Q ≤ X^(1/2+θ)
  low : X^(30*ω) ≤ W

structure Inner (X ε θ ω W Q : ℝ) : Prop extends Ambient X ε where
  height : 100*ε ≤ ω
  smallHeight : ω ≤ 1/10^7
  level : θ ≤ 1/10000
  qlevel : Q ≤ X^(1/2+θ)
  qmin : X^(1/2-30*ω) ≤ Q
  low : X^(20*ω) ≤ W

theorem Inner.qpos (h : Inner X ε θ ω W Q) : 0 < Q := (Real.rpow_pos_of_pos h.xp _).trans_le h.qmin

theorem Inner.max (h : Inner X ε θ ω W Q) : Q ≤ X :=
  h.top ⟨h.qpos.le,h.qlevel⟩ (by linarith [h.level])

theorem Zone.max (h : Zone X ε θ ω W Q) : Q ≤ X :=
  h.top ⟨h.qpos.le,h.qlevel⟩ (by linarith [h.level])

theorem Zone.positive (h : Zone X ε θ ω W Q) : 0 < ω := by linarith [h.pos,h.height]

theorem Zone.inner (h : Zone X ε θ ω W Q) (hl : X^(1/2-25*ω) ≤ Q)
    (hR : Q/X^(3*ω) ≤ R) (hR' : R ≤ Q) (ht : W/X^(3*ω) ≤ T) :
    Inner X ε θ ω T R := by
  refine ⟨h.toAmbient,h.height,h.smallHeight,h.level,hR'.trans h.qlevel,?_,?_⟩
  · refine le_trans ?_ hR
    rw [le_div_iff₀ (Real.rpow_pos_of_pos h.xp _),← Real.rpow_add h.xp]
    exact h.toAmbient.low hl (by linarith [h.positive])
  refine le_trans ?_ ht
  rw [le_div_iff₀ (Real.rpow_pos_of_pos h.xp _),← Real.rpow_add h.xp]
  exact h.toAmbient.low h.low (by linarith [h.positive])

theorem Zone.rare (h : Zone X ε θ ω W Q) :
    4*Q/X^ω * ((1+(X^ε)^2)*((1+X^(1+8*ε)/Q)*X^(7*ε))) ≤ X^(1-ω/2-ε) := by
  have hp := h.xp
  have hq := h.qpos
  have he := h.pos
  have ho := h.height
  have h₁ := h.pair h.c1 ((h.pow ε).nat 2 hp)
  have h₂ := h.pair (show Cover X Q 1 from ⟨hq.le,h.max.trans_eq (Real.rpow_one X).symm⟩)
    (h.pow (1+8*ε))
  have h₃ := ((((h.fix (c:=4) (by norm_num) (by norm_num)).mul h₁ hp).mul h₂ hp).mul
    (h.pow (7*ε)) hp).div (le_refl (X^ω)) hp
  refine le_trans (le_of_eq ?_) (h₃.weaken h.one ?_).le
  · field_simp
  push_cast
  rw [max_eq_right (by linarith : 0 ≤ ε*2),max_eq_right (by linarith : 1 ≤ 1+8*ε)]
  linarith

theorem Zone.main (h : Zone X ε θ ω W Q) :
    3*X^(3*ω)*(X^ω)^2*X^(1-11*ω) ≤ X^(1-ω/2-ε) := by
  have hp := h.xp
  have he := (((h.fix (c:=3) (by norm_num) (by norm_num)).mul (h.pow (3*ω)) hp).mul
    ((h.pow ω).nat 2 hp) hp).mul (h.pow (1-11*ω)) hp
  exact (he.weaken h.one (by push_cast;linarith [h.height,h.pos])).le

end
end
end Collisions.Progressions
