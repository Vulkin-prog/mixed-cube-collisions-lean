module

public import MixedCube.Spacing
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Counting witnesses while controlling the loss from discarded fibres -/

namespace Collisions
open Finset
open scoped Classical

@[expose] public section
noncomputable section

variable {ι κ : Type*} {s : Finset ι} {t : Finset κ} {C W : ℝ}

theorem count_filter {P : ι → Prop} [DecidablePred P] :
    ((s.filter P).card:ℝ) = ∑ i ∈ s, if P i then (1:ℝ) else 0 := by
  rw [← sum_filter]
  simp

theorem count_swap (s : Finset ι) (t : Finset κ) (P : ι → κ → Prop)
    [∀ i, DecidablePred (P i)] :
    (∑ i ∈ s, ((t.filter (P i)).card:ℝ)) =
    ∑ j ∈ t, ((s.filter fun i => P i j).card:ℝ) := by
  simp_rw [count_filter]
  rw [sum_comm]

/-- Every input has at least W witnesses in t and every witness is charged
at most C times. -/
theorem witnesses (P : ι → κ → Prop)
    (h : ∀ i ∈ s, W ≤ (t.filter (P i)).card)
    (k : ∀ j ∈ t, ((s.filter fun i => P i j).card:ℝ) ≤ C) :
    s.card*W ≤ t.card*C := by
  have hh := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,count_swap] at hh
  exact hh.trans ((sum_le_sum k).trans_eq (by simp))

theorem count_rest {s a b : Finset ι} [DecidableEq ι]
    (h : ∀ i ∈ s, i ∈ a ∨ i ∈ b) :
    (s.card:ℝ) ≤ a.card+(b.card:ℝ) := by
  have he : s ⊆ a ∪ b := fun i hi => mem_union.mpr (h i hi)
  exact_mod_cast (card_le_card he).trans (card_union_le a b)

theorem weighted_filter (s : Finset ι) (P : ι → Prop) [DecidablePred P] (f : ι → ℝ)
    (hn : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, P i → W ≤ f i) :
    (s.filter P).card*W ≤ ∑ i ∈ s, f i := by
  obtain hh := sum_le_sum (s := s.filter P) (f := fun _ => W) (g := f) fun i hi =>
    h i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  rw [sum_const,nsmul_eq_mul] at hh
  exact hh.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => hn i hi)

theorem filter_bound (s : Finset ι) (P : ι → Prop) [DecidablePred P] (f : ι → ℝ)
    (hf : ∀ i ∈ s, P i → f i ≤ C) :
    (∑ i ∈ s with P i, f i) ≤ (s.filter P).card*C :=
  (sum_le_sum (g := fun _ => C) fun i hi => hf i (mem_filter.mp hi).1
    (mem_filter.mp hi).2).trans_eq (by simp)

end
end
end Collisions
