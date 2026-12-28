module

public import MixedCube.SmallPowers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Choosing the smaller partner to avoid auxiliary lifting in the unbalanced alternative -/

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


/-- The selected factors have sizes X^k, X^l, and X^(1-k-l).
The second factor will be a single interval. -/
structure SplitSize (k l : ℝ) : Prop where
  short : 165/1000 ≤ l
  order : l ≤ k
  long : 1/2 ≤ k+l
  partner : k ≤ 1-(k+l)
  upper : k+l ≤ 6/10
  shape : k+l ≤ 558/1000 ∨ k+l+2*l ≤ 1

def Split (p : List Side) :=
  ∃ (a : List Side) (r : Side) (b : List Side), p.Perm (a ++ r::b) ∧
    SplitSize (totalPower a) r.power

theorem Split.perm (h : Split p) (hp : p'.Perm p) : Split p' := by
  obtain ⟨a,r,b,ha,hb⟩ := h
  exact ⟨a,r,b,hp.trans ha,hb⟩

theorem partner_split (hp : p.Perm (p₁ ++ r₁::p₂)) (ht : totalPower p = 1)
    (hl : 165/1000 ≤ r₁.power) (ha : r₁.power ≤ totalPower p₁)
    (hb : 2*r₁.power ≤ totalPower p₂) (hu : totalPower p₁ ≤ 1/2) (hv : totalPower p₂ ≤ 1/2) :
    Split p := by
  rw [power_perm hp,power_append,power_cons] at ht
  rcases le_total (totalPower p₁) (totalPower p₂) with h|h
  · exact ⟨p₁,r₁,p₂,hp,hl,ha,by linarith,by linarith,by linarith,.inr (by linarith)⟩
  have he : (p₁ ++ r₁::p₂).Perm (p₂ ++ r₁::p₁) := by
    exact List.perm_middle.trans ((List.perm_append_comm.cons _).trans List.perm_middle.symm)
  exact ⟨p₂,r₁,p₁,hp.trans he,hl,by linarith,by linarith,by linarith,by linarith,.inr (by linarith)⟩

theorem direct_split (hp : p.Perm (p₁ ++ r₁::p₂)) (hl : 165/1000 ≤ r₁.power)
    (ho : r₁.power ≤ totalPower p₁) (hs : 1/2 ≤ totalPower p₁+r₁.power)
    (hu : totalPower p₁+r₁.power ≤ 558/1000) :
    Split p :=
  ⟨_,_,_,hp,hl,ho,hs,by linarith,by linarith,.inl hu⟩

end
end
end Collisions.Progressions
