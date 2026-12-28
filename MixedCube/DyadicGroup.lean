module

public import MixedCube.BoxZone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Splitting each independent group before applying the uniform estimates -/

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


structure GroupAt (P : Test) (X ε t : ℝ) : Prop where
  lower : 0 ≤ t
  upper : t ≤ 1-ε
  weights : Strip P (X^t) (X^(t+ε)) (X^ε)

theorem GroupAt.range (p : GroupAt P X ε t₁) (hx : Ambient X ε) :
    1 ≤ X^(t₁+ε) ∧ X^(t₁+ε) ≤ 2*X := by
  refine ⟨Real.one_le_rpow hx.one (by linarith [p.lower,hx.pos]),?_⟩
  exact (hx.top (hx.pow _) (by linarith [p.upper])).trans (by linarith [hx.xp])

theorem GroupAt.left (p : GroupAt P X ε t₁) (hx : Ambient X ε) (hb : 0 ≤ B)
    (he : ∀ t, Near X ε t₁ t → ∀ u, Point t (X^ε) u →
      cost (combine (onSet (box t) u) P') U W Q ≤ B) :
    cost (combine P P') U W Q ≤ X^ε*B := by
  obtain ⟨hl,hr⟩ := p.range hx
  exact p.weights.cost_left hx.logs.pos.le hx.logs hl hr hb fun t ht he' hu =>
    he t ⟨hx.half he',ht.le,hu⟩

theorem GroupAt.right (p : GroupAt P X ε t₁) (hx : Ambient X ε) (hb : 0 ≤ B)
    (he : ∀ t, Near X ε t₁ t → ∀ u, Point t (X^ε) u →
      cost (combine P' (onSet (box t) u)) U W Q ≤ B) :
    cost (combine P' P) U W Q ≤ X^ε*B := by
  obtain ⟨hl,hr⟩ := p.range hx
  exact p.weights.cost_right hx.logs.pos.le hx.logs hl hr hb fun t ht he' hu =>
    he t ⟨hx.half he',ht.le,hu⟩

theorem two_groups (h : Zone X ε θ ω W Q) (p : GroupAt P₁ X ε t₁) (p' : GroupAt P₂ X ε t₂)
    (he : ∀ M N F G, Near X ε t₁ M → Near X ε t₂ N → Point M (X^ε) F → Point N (X^ε) G →
      cost (pair M N F G) (X^ω) W Q ≤ X^(1-ω/2)) :
    cost (combine P₁ P₂) (X^ω) W Q ≤ X^(1-ω/3) := by
  have hp := h.xp
  refine le_trans (b:=X^ε*(X^ε*X^(1-ω/2))) ?_ ?_
  · refine p.left h.toAmbient (by positivity) fun M hM F hF =>
      p'.right h.toAmbient (by positivity) fun N hN G hG => he M N F G hM hN hF hG
  rw [← Real.rpow_add hp,← Real.rpow_add hp]
  exact h.order (by linarith [h.height,h.pos])

theorem three_groups (h : Zone X ε θ ω W Q) (p : GroupAt P₁ X ε t₁) (p' : GroupAt P₂ X ε t₂)
    (p'' : GroupAt P₃ X ε t₃)
    (he : ∀ M N T F G v, Near X ε t₁ M → Near X ε t₂ N → Near X ε t₃ T →
      Point M (X^ε) F → Point N (X^ε) G → Point T (X^ε) v →
      cost (combine (pair M N F G) (onSet (box T) v)) (X^ω) W Q ≤ X^(1-ω/2)) :
    cost (combine (combine P₁ P₂) P₃) (X^ω) W Q ≤ X^(1-ω/3) := by
  have hp := h.xp
  refine le_trans (b:=X^ε*(X^ε*(X^ε*X^(1-ω/2)))) ?_ ?_
  · rw [combine_assoc]
    refine p.left h.toAmbient (by positivity) fun M hM F hF => ?_
    rw [swap_onSet]
    refine p'.left h.toAmbient (by positivity) fun N hN G hG => ?_
    rw [swap_onSet,← combine_assoc]
    exact p''.right h.toAmbient (by positivity) fun T hT v hv => he M N T F G v hM hN hT hF hG hv
  rw [← Real.rpow_add hp,← Real.rpow_add hp,← Real.rpow_add hp]
  exact h.order (by linarith [h.height,h.pos])

end
end
end Collisions.Progressions
