module

public import MixedCube.StripProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Splitting collected weights into dyads without multiple counting -/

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


open FreeNumerator (cover cover_mem cover_pos)

theorem Strip.pieces (h : Strip P M N A) (ha : 0 ≤ A) :
    ∃ w : ℝ → ℕ → ℂ, P = ∑ t ∈ cover M N, onSet (box t) (w t) ∧
      ∀ t ∈ cover M N, Point t A (w t) := by
  obtain ⟨I,u,rfl,h⟩ := h
  have he (i : ℕ) : ∃ t, i ∈ I → t ∈ cover M N ∧ i ∈ box t := by
    by_cases hi : i ∈ I
    · obtain ⟨hp,hl,hr,_⟩ := h i hi
      obtain ⟨t,ht,hi⟩ := cover_mem hp hl hr
      exact ⟨t,fun _ => ⟨ht,hi⟩⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose v hv using he
  let J (t : ℝ) := I.filter fun i => v i = t
  have hj (t : ℝ) : J t ⊆ box t := by
    intro i hi
    obtain ⟨hi₀,rfl⟩ := mem_filter.mp hi
    exact (hv _ hi₀).2
  refine ⟨fun t i => if i ∈ J t then u i else 0,?_,?_⟩
  · have hh : onSet I u = ∑ t ∈ cover M N, onSet (J t) u := by
      ext g
      rw [onSet_apply,LinearMap.sum_apply]
      exact (sum_fiberwise_of_maps_to (g:=v) (fun i hi => (hv i hi).1) (fun i => u i*g i)).symm
    exact hh.trans (sum_congr rfl fun t _ => onSet_extend (hj t) u)
  intro t _ i _
  dsimp only
  split
  next hi => exact (h i (mem_filter.mp hi).1).2.2.2
  simpa using ha

theorem Strip.cost_left (h : Strip P M N A) (ha : 0 ≤ A) (hz : Logs X Z)
    (hn : 1 ≤ N) (hn' : N ≤ 2*X) (hb : 0 ≤ B)
    (he : ∀ t, 0 < t → M ≤ 2*t → t ≤ N → ∀ u, Point t A u →
      cost (combine (onSet (box t) u) P') U W Q ≤ B) :
    cost (combine P P') U W Q ≤ Z*B := by
  obtain ⟨w,rfl,hw⟩ := h.pieces ha
  rw [combine_sum_left]
  refine (cost_total ?_).trans (mul_le_mul_of_nonneg_right (hz.cover_size M hn hn') hb)
  intro t ht
  exact he t (cover_pos ht) (mem_filter.mp ht).2.1 (mem_filter.mp ht).2.2.le _ (hw _ ht)

theorem Strip.cost_right (h : Strip P M N A) (ha : 0 ≤ A) (hz : Logs X Z)
    (hn : 1 ≤ N) (hn' : N ≤ 2*X) (hb : 0 ≤ B)
    (he : ∀ t, 0 < t → M ≤ 2*t → t ≤ N → ∀ u, Point t A u →
      cost (combine P' (onSet (box t) u)) U W Q ≤ B) :
    cost (combine P' P) U W Q ≤ Z*B := by
  obtain ⟨w,rfl,hw⟩ := h.pieces ha
  rw [combine_sum_right]
  refine (cost_total ?_).trans (mul_le_mul_of_nonneg_right (hz.cover_size M hn hn') hb)
  intro t ht
  exact he t (cover_pos ht) (mem_filter.mp ht).2.1 (mem_filter.mp ht).2.2.le _ (hw _ ht)

end
end
end Collisions.Progressions
