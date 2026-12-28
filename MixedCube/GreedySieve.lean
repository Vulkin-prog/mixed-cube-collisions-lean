module

public import MixedCube.Covers
public import KloostermanComplements.BalancedScale
public import PrimeVariance.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Extracting arc concentration by a finite separated selection -/

namespace Collisions.Cube
open Finset Complements Rows Amplification
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate


variable {ι : Type*} {N : ℝ} {I : Finset ι} {f : ι → ℝ} {B : ℝ}

def window (I : Finset ι) (f : ι → ℝ) (N b : ℝ) :=
  I.filter fun i => Near (f i-b) (1/N)

theorem greedy (hn : 0 < N) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ b, ((window I f N b).card:ℝ) ≤ B) :
    ∃ U ⊆ I, PrimeVariance.Grid.Separated U f N ∧ ∑ i ∈ I, w i ≤ B*∑ i ∈ U, w i := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases hI : I.Nonempty
    · obtain ⟨i,hi,hu⟩ := I.exists_max_image w hI
      let S := window I f N (f i)
      let R := I \ S
      have hh : S ⊆ I := filter_subset _ _
      have hs : i ∈ S := mem_filter.mpr ⟨hi,Near.abs (by rw [sub_self,abs_zero];positivity)⟩
      have hr : R ⊂ I := ⟨sdiff_subset,fun he => (mem_sdiff.mp (he hi)).2 hs⟩
      have hv (b : ℝ) : ((window R f N b).card:ℝ) ≤ B :=
        (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hr.1))).trans (h b)
      obtain ⟨U,hU,hsep,hb⟩ := ih R hr hv
      have hz (j : ι) (hj : j ∈ U) (k : ℤ) : 1 ≤ N*|f j-f i-k| := by
        have h1 := mem_sdiff.mp (hU hj)
        rw [mul_comm,← div_le_iff₀ hn]
        exact le_of_not_gt fun hl => h1.2 (mem_filter.mpr ⟨h1.1,k,hl.le⟩)
      have hi' : i ∉ U := fun hi' => (mem_sdiff.mp (hU hi')).2 hs
      refine ⟨insert i U,insert_subset hi (hU.trans hr.1),?_,?_⟩
      · intro x hx y hy hn k
        rcases mem_insert.mp hx with rfl|hx1 <;> rcases mem_insert.mp hy with rfl|hy1
        · exact absurd rfl hn
        · simpa only [Int.cast_neg,show f y-f x- -(k:ℝ) = -(f x-f y-k) by ring,abs_neg]
            using hz y hy1 (-k)
        · exact hz x hx1 k
        · exact hsep _ hx1 _ hy1 hn k
      · have hb' : (∑ j ∈ S, w j) ≤ B*w i := by
          refine (sum_le_sum (g := fun _ => w i) fun j hj => hu j (hh hj)).trans ?_
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (h _) (hw _)
        rw [← sum_sdiff hh,sum_insert hi',mul_add,add_comm]
        exact add_le_add hb' hb
    · refine ⟨∅,empty_subset _,fun _ hx => (notMem_empty _ hx).elim,?_⟩
      simp [not_nonempty_iff_eq_empty.mp hI]

end
end
end Collisions.Cube
