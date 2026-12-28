module

public import MixedCube.Choose4
public import MixedCube.Choose5
public import MixedCube.Choose6
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # An exhaustive selection with the complementary exponent at least the larger chosen exponent -/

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


def Options (p : List Side) :=
  ShortPart p ∨
    (∃ (a : List Side) (r : Side), p.Perm (a++[r]) ∧ 495/1000 ≤ r.power) ∨
    (∃ a r s t, p.Perm (a++[r,s,t]) ∧ Tiny a ∧ Major [r,s,t]) ∨
    Split p

theorem choose_interval (hp : p.Perm (p₀ ++ r₁::p₁))
    (hf : 495/1000 ≤ r₁.power) : Options p := by
  refine .inr (.inl ⟨p₀++p₁,r₁,?_,hf⟩)
  rw [List.append_assoc]
  exact hp.trans (List.Perm.append_left p₀ (by simpa using
    (List.perm_middle (a:=r₁) (l₁:=p₁) (l₂:=[])).symm))

theorem choose_groups (h : Packed X ε p) : Options p := by
  rcases sorted_parts h with hs|⟨a,b,hp,ha,ht,hm,ho,hb⟩
  · exact .inl hs
  have he := (power_perm hp).symm.trans h.mass
  match b with
  | [] =>
    rw [List.append_nil] at he
    unfold Tiny at ht
    linarith
  | r::b =>
    by_cases hf : 495/1000 ≤ r.power
    · exact choose_interval hp hf
    refine .inr (.inr ?_)
    match b with
    | [] =>
      simp only [power_append,power_cons,power_nil,add_zero] at he
      unfold Tiny at ht
      linarith
    | [s] =>
      simp [Ordered] at ho
      simp only [power_append,power_cons,power_nil,add_zero] at he
      unfold Tiny at ht
      linarith
    | [s,t] => exact .inl ⟨_,_,_,_,hp,ht,hm⟩
    | [s,t,u] => exact .inr ((choose_4 he ha ht hm ho (by linarith)).perm hp)
    | [s,t,u,v] => exact .inr ((choose_5 he ha hm ho).perm hp)
    | [s,t,u,v,w] => exact .inr ((choose_6 he ha hm ho).perm hp)
    | _::_::_::_::_::_::_ => simp at hb;omega

end
end
end Collisions.Progressions
