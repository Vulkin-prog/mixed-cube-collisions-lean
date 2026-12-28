module

public import MixedCube.TestSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Product tests with a prescribed range and a uniform coefficient bound -/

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


variable {P₁ P₂ P₃ : Test} {A₁ A₂ : ℝ}

def Strip (P : Test) (M N A : ℝ) :=
  ∃ (I : Finset ℕ) (u : ℕ → ℂ), P = onSet I u ∧
    ∀ i ∈ I, 0 < i ∧ M ≤ i ∧ (i:ℝ) ≤ N ∧ ‖u i‖ ≤ A

theorem Strip.one : Strip atOne 1 1 1 := by
  refine ⟨{1},1,rfl,?_⟩
  simp

theorem Strip.of_point (hm : 0 ≤ M) (hf : Point M A F) :
    Strip (onSet (box M) F) M (2*M) A := by
  refine ⟨_,_,rfl,fun i hi => ?_⟩
  obtain ⟨hl,hu⟩ := (inside hm).mp hi
  exact ⟨in_box hi,hl.le,hu,hf i hi⟩

theorem Strip.enlarge (h : Strip P M N A) (hl : U ≤ M) (hu : N ≤ V) (ha : A ≤ B) :
    Strip P U V B := by
  obtain ⟨I,u,rfl,h⟩ := h
  exact ⟨_,_,rfl,fun i hi => ⟨(h i hi).1,hl.trans (h i hi).2.1,(h i hi).2.2.1.trans hu,
    (h i hi).2.2.2.trans ha⟩⟩

theorem Strip.card (hn : 0 ≤ N) (h : Strip P M N A) :
    ∃ (I : Finset ℕ) (u : ℕ → ℂ), P = onSet I u ∧ (I.card:ℝ) ≤ N ∧
      ∀ i ∈ I, ‖u i‖ ≤ A := by
  obtain ⟨I,u,rfl,h⟩ := h
  have he : I ⊆ upto N := fun i hi => (FreeNumerator.mem_upto hn).mpr
    ⟨(h i hi).1,(h i hi).2.2.1⟩
  exact ⟨I,u,rfl,(Nat.cast_le.mpr (card_le_card he)).trans (upto_card hn),
    fun _ hi => (h _ hi).2.2.2⟩

theorem Strip.twist (h : Strip P M N A) (χ : DC d) :
    Strip (twisted P χ) M N A := by
  obtain ⟨I,u,rfl,h⟩ := h
  rw [twisted,onSet_weight]
  refine ⟨_,_,rfl,fun i hi => ?_⟩
  obtain ⟨hp,hl,hr,hu⟩ := h i hi
  refine ⟨hp,hl,hr,?_⟩
  rw [Pi.mul_apply,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans hu

theorem Strip.comm (h : Strip P M N A) (R : Test) : combine P R = combine R P := by
  obtain ⟨_,_,rfl,_⟩ := h
  exact combine_onSet_comm ..

theorem Strip.swap (h : Strip P M N A) (R S : Test) :
    combine P (combine R S) = combine R (combine P S) := by
  rw [← combine_assoc,h.comm,combine_assoc]

end
end
end Collisions.Progressions
