module

public import MixedCube.CommonCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A single sieve bound for groups of arbitrary constant width -/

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

open FreeNumerator.Conduct (twistI chare chare_nn in_window window one_dyad)
open FreeNumerator (cover cover_mem cover_pos)

theorem Strip.fee_left (h : Strip P M N A) (ha : 0 ≤ A) (hz : Logs X Z)
    (hn : 1 ≤ N) (hn' : N ≤ 2*X) (hb : 0 ≤ B)
    (he : ∀ t, 0 < t → M ≤ 2*t → t ≤ N → ∀ u, Point t A u →
      fee (combine (onSet (box t) u) P') Q W D ≤ B) :
    fee (combine P P') Q W D ≤ Z*B := by
  obtain ⟨w,rfl,hw⟩ := h.pieces ha
  rw [combine_sum_left]
  refine (fee_total ?_).trans (mul_le_mul_of_nonneg_right (hz.cover_size M hn hn') hb)
  intro t ht
  exact he t (cover_pos ht) (mem_filter.mp ht).2.1 (mem_filter.mp ht).2.2.le _ (hw _ ht)

theorem Strip.fee_right (h : Strip P M N A) (ha : 0 ≤ A) (hz : Logs X Z)
    (hn : 1 ≤ N) (hn' : N ≤ 2*X) (hb : 0 ≤ B)
    (he : ∀ t, 0 < t → M ≤ 2*t → t ≤ N → ∀ u, Point t A u →
      fee (combine P' (onSet (box t) u)) Q W D ≤ B) :
    fee (combine P' P) Q W D ≤ Z*B := by
  obtain ⟨w,rfl,hw⟩ := h.pieces ha
  rw [combine_sum_right]
  refine (fee_total ?_).trans (mul_le_mul_of_nonneg_right (hz.cover_size M hn hn') hb)
  intro t ht
  exact he t (cover_pos ht) (mem_filter.mp ht).2.1 (mem_filter.mp ht).2.2.le _ (hw _ ht)

structure Space (X M N U V K W D : ℝ) : Prop where
  left : 2 ≤ M
  right : 2 ≤ U
  full : M ≤ N
  full' : U ≤ V
  range : N ≤ 2*X
  range' : V ≤ 2*X
  cap : 1 ≤ D
  extent : D ≤ 2*X
  room : Room K W D (M/2) (U/2)

theorem Space.sieve (h : Space X M N U V K W D) (hx : Logs X Z) (hq : 0 < Q) (hQ : Q ≤ X)
    (h₁ : Strip P M N A) (h₂ : Strip P' U V A) (ha : 0 ≤ A) :
    fee (combine P P') Q W D ≤ Z^2*(6*Z^7*A^2*N*V/K) := by
  have hn : 1 ≤ N := by linarith [h.left,h.full]
  have hv : 1 ≤ V := by linarith [h.right,h.full']
  have hp := h.room.pos
  have hz := hx.pos
  rw [sq Z,mul_assoc Z]
  refine h₁.fee_left ha hx hn h.range (by positivity) ?_
  intro m hm hl hr u hu
  refine h₂.fee_right ha hx hv h.range' (by positivity) ?_
  intro n hn' hl' hr' v hv'
  have ht : Room K W D m n := by
    refine ⟨hp,h.room.low,h.room.left.trans (by linarith),h.room.right.trans (by linarith),
      h.room.volume.trans ?_⟩
    exact mul_le_mul (by linarith) (by linarith) (by linarith [h.right]) hm.le
  have he := Progressions.sieve hx hq hQ (by linarith [h.left]) (by linarith [h.right])
    ht h.cap h.extent (A:=2*A^2) (by positivity) (dyad_energy hm.le hu) (dyad_energy hn'.le hv')
  refine he.trans ?_
  calc
    _ = 6*Z^7*A^2*m*n/K := by ring
    _ ≤ _ := by gcongr

end
end
end Collisions.Progressions
