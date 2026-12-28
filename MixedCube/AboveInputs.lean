module

public import MixedCube.OpenInputs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Preserving one untampered interval above the central range -/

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


theorem above_dyads (h : Zone X ε θ ω W Q) (hξ : ξ ≤ 1/10) (hw : W ≤ X^ξ)
    (hs : AboveEstimate X ε θ ω δ ξ)
    (hl : SplitSize t₁ t₂) (hr : 1/2+δ < t₁+t₂) (hm : Near X ε t₁ M)
    (hn : Near X ε (1-(t₁+t₂)) N) (hj : Segment (X^t₂) J)
    (hf : Point M (X^ε) F) (hg : Point N (X^ε) G) :
    cost (combine (combine (onSet (box M) F) (onSet J 1)) (onSet (box N) G))
      (X^ω) W Q ≤ X^(1-ω/2) := by
  let v (i : ℕ) := if i ∈ J then (1:ℂ) else 0
  have he : onSet J 1 = onSet (box (X^t₂)) v := onSet_extend hj.sub 1
  have hv : Point (X^t₂) (X^ε) v := by
    intro i _
    unfold v
    split <;> simp [h.logs.one,h.logs.pos.le]
  have hV : Near X ε t₂ (X^t₂) :=
    (Between.id h.xp _).widen h.one (by linarith [h.pos]) (by linarith [h.pos])
  have hp := triple_balanced h.toAmbient hm hV hn (by linarith [hl.long]) (by linarith [hl.upper])
    hf hv hg
  rw [he]
  refine hp.lift_adjust h ?_
  intro d hd χ a b ha T R hi ht
  refine ⟨X^ξ,ht.trans hw,h.order hξ,?_⟩
  rw [combine_twist,twist_pair,twist_onSet]
  apply hs T R hi a b ha t₁ t₂ hl hr M _ N _ _ _ hm rfl hn
    (through_point hf χ) (through_point hg χ)
  exact ⟨d,χ,J,hd,hj,fun i => by simp [through,v,ite_mul]⟩

theorem above_groups (h : Zone X ε θ ω W Q) (hξ : ξ ≤ 1/10) (hw : W ≤ X^ξ)
    (hs : AboveEstimate X ε θ ω δ ξ)
    (hl : SplitSize t₁ t₂) (hr : 1/2+δ < t₁+t₂) (p : GroupAt P₁ X ε t₁)
    (p' : GroupAt P₃ X ε (1-(t₁+t₂))) (hj : Segment (X^t₂) J) :
    cost (combine (combine P₁ (onSet J 1)) P₃) (X^ω) W Q ≤ X^(1-ω/3) := by
  have hp := h.xp
  refine le_trans (b:=X^ε*(X^ε*X^(1-ω/2))) ?_ ?_
  · rw [combine_assoc]
    refine p.left h.toAmbient (by positivity) fun M hM F hF => ?_
    rw [← combine_assoc]
    exact p'.right h.toAmbient (by positivity) fun N hN G hG =>
      above_dyads h hξ hw hs hl hr hM hN hj hF hG
  rw [← Real.rpow_add hp,← Real.rpow_add hp]
  exact h.order (by linarith [h.height,h.pos])

end
end
end Collisions.Progressions
