module

public import MixedCube.WideSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Four remaining intervals and an arbitrary auxiliary weight -/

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

theorem choose_4 (ht : totalPower (p++[r₁,r₂,r₃,r₄]) = 1)
    (hp : 0 ≤ totalPower p) (h : Tiny p) (hm : Major [r₁,r₂,r₃,r₄])
    (ho : Ordered [r₁,r₂,r₃,r₄]) (hf : r₁.power < 495/1000) :
    Split (p++[r₁,r₂,r₃,r₄]) := by
  unfold Tiny at h
  simp only [power_append,power_cons,power_nil,add_zero] at ht
  simp [Major,Ordered,List.pairwise_cons] at hm ho
  by_cases hh : totalPower p + (r₂.power+r₃.power) ≤ 1/2
  · have hh' : (p++[r₂,r₃,r₄]).Perm (r₄::(p++[r₂,r₃])) := by
      simpa using (List.perm_middle (a:=r₄) (l₁:=p++[r₂,r₃]) (l₂:=[]))
    have he := (List.perm_middle (a:=r₁) (l₁:=p) (l₂:=[r₂,r₃,r₄])).trans (hh'.cons _)
    apply partner_split (p₁:=[r₁]) (p₂:=p++[r₂,r₃]) (r₁:=r₄) he
    all_goals try simp only [power_append,power_cons,power_nil,add_zero]
    all_goals linarith
  have he : [r₁,r₂,r₃,r₄].Perm [r₂,r₃,r₁,r₄] :=
    (List.perm_middle (l₁:=[r₂,r₃]) (l₂:=[r₄])).symm
  refine direct_split (p₁:=p++[r₂]) (p₂:=[r₁,r₄]) (r₁:=r₃) ?_ ?_ ?_ ?_ ?_
  · simpa using he.append_left p
  all_goals try simp only [power_append,power_cons,power_nil,add_zero]
  all_goals linarith

end
end
end Collisions.Progressions
