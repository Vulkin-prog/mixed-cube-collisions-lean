module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Interval packing and counting fibres with real bounds -/

namespace Collisions
open Finset
open scoped Classical

@[expose] public section
noncomputable section

variable {ι κ : Type*} {s : Finset ι} {t : Finset κ} {P R C : ℝ}

/-- A separated set in an arbitrary translate of a real interval. -/
theorem packing (f : ι → ℝ) (hp : 0 < P) (hr : 0 ≤ R)
    (hu : ∀ i ∈ s, ∀ j ∈ s, f i - f j ≤ R)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P ≤ |f i - f j|) :
    (s.card:ℝ) ≤ 1 + R/P := by
  by_cases h : s.Nonempty
  · obtain ⟨z,hz,hmin⟩ := s.exists_min_image f h
    let r (i : ι) := (f i-f z)/P
    have hr' (i) (hi : i ∈ s) : 0 ≤ r i := div_nonneg (sub_nonneg.mpr (hmin i hi)) hp.le
    have hc : s.card ≤ (range (⌊R/P⌋₊+1)).card := by
      refine card_le_card_of_injOn (fun i => ⌊r i⌋₊) ?_ ?_
      · intro i hi
        exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.floor_mono
          (div_le_div_of_nonneg_right (hu i hi z hz) hp.le)))
      · intro i hi j hj he
        by_contra hn
        change ⌊r i⌋₊ = ⌊r j⌋₊ at he
        have h1 := Nat.floor_le (hr' i hi)
        have h2 := Nat.lt_floor_add_one (r i)
        rw [he] at h1 h2
        have hh : |r i - r j| < 1 := by
          rw [abs_lt]
          constructor <;> linarith [Nat.floor_le (hr' j hj),Nat.lt_floor_add_one (r j)]
        unfold r at hh
        rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hp,
          div_lt_iff₀ hp,one_mul] at hh
        exact hh.not_ge (hd i hi j hj hn)
    rw [card_range] at hc
    exact (Nat.cast_le (α := ℝ) |>.mpr hc).trans (by
      push_cast
      linarith [Nat.floor_le (div_nonneg hr hp.le)])
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    positivity

theorem fibre_sum [DecidableEq κ] (f : ι → κ) (ht : Set.MapsTo f s t)
    (hc : ∀ v ∈ t, ((s.filter (fun i => f i = v)).card:ℝ) ≤ C) :
    (s.card:ℝ) ≤ t.card*C := by
  rw [card_eq_sum_card_fiberwise ht,Nat.cast_sum]
  exact (sum_le_sum hc).trans_eq (by simp)

theorem by_image [DecidableEq κ] (f : ι → κ)
    (hc : ∀ v ∈ s.image f, ((s.filter (fun i => f i = v)).card:ℝ) ≤ C) :
    (s.card:ℝ) ≤ (s.image f).card*C :=
  fibre_sum f (fun _ hi => mem_image_of_mem f hi) hc

theorem of_cover (u : κ → Finset ι) (h : ∀ i ∈ s, ∃ d ∈ t, i ∈ u d)
    (hb : ∀ d ∈ t, ((u d).card:ℝ) ≤ C) : (s.card:ℝ) ≤ t.card*C := by
  have he : s ⊆ t.biUnion u := fun i hi => mem_biUnion.mpr (h i hi)
  refine (Nat.cast_le.mpr ((card_le_card he).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  exact (sum_le_sum hb).trans_eq (by simp)

end
end
end Collisions
