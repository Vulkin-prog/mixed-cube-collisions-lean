module

public import MixedCube.Incidence
public import MixedCube.LinearTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A single exceptional set for all lengths of one-sided intervals -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {M R V a b : ℝ} {S A : Finset ℤ} {r : ℤ}

/-- Neighbours strictly to the right at distance at most V. -/
def ahead (S : Finset ℤ) (r : ℤ) (V : ℝ) :=
  S.filter fun y : ℤ => r < y ∧ (y:ℝ)-r ≤ V

theorem mem_ahead {y : ℤ} : y ∈ ahead S r V ↔ y ∈ S ∧ r < y ∧ (y:ℝ)-r ≤ V :=
  mem_filter

/-- All real lengths are tested, including lengths chosen after the slopes. -/
def Rich (M R : ℝ) (S : Finset ℤ) (r : ℤ) : Prop :=
  ∀ V : ℝ, 100000*R ≤ V → V ≤ M → V/(2000*R) ≤ (ahead S r V).card

theorem sparse (hr : 0 < R) (ha : a ≤ b+M)
    (hs : A ⊆ S) (hl : ∀ i ∈ A, a ≤ (i:ℝ) ∧ (i:ℝ) ≤ b)
    (h : ∀ i ∈ A, ¬Rich M R S i) :
    (A.card:ℝ) ≤ (b+M-a)/(1000*R) := by
  induction A using Finset.strongInductionOn generalizing a with
  | _ A ih =>
    by_cases hn : A.Nonempty
    · let i := A.min' hn
      have hi : i ∈ A := A.min'_mem hn
      have hu := h i hi
      unfold Rich at hu
      push Not at hu
      obtain ⟨V,hv,hv',hf⟩ := hu
      let F := A.filter fun y : ℤ => (y:ℝ) ≤ i+V
      have hj : i ∈ F := mem_filter.mpr ⟨hi,by linarith⟩
      have hb : (F.card:ℝ) ≤ V/(1000*R) := by
        have hg : F ⊆ insert i (ahead S i V) := by
          intro y hy
          obtain ⟨hy,hc⟩ := mem_filter.mp hy
          have ht : i ≤ y := A.min'_le y hy
          exact mem_insert.mpr (ht.eq_or_lt.imp Eq.symm fun hy' =>
            mem_ahead.mpr ⟨hs hy,hy',by linarith⟩)
        have hk := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hg).trans (card_insert_le ..))
        push_cast at hk
        have hg' : 1 ≤ V/(2000*R) := by rw [le_div_iff₀ (by positivity)];linarith
        linarith [show V/(1000*R) = 2*(V/(2000*R)) by ring]
      have he : F ⊆ A := filter_subset _ _
      have ht := hl i hi
      have hm' := ih (A \ F) (sdiff_ssubset he ⟨_,hj⟩) (a := (i:ℝ)+V)
        (by linarith) (Subset.trans sdiff_subset hs) (by
          intro y hy
          obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
          exact ⟨(lt_of_not_ge (fun hh => hn (mem_filter.mpr ⟨hy,hh⟩))).le,(hl y hy).2⟩)
        (fun y hy => h y (mem_sdiff.mp hy).1)
      rw [← card_sdiff_add_card_eq_card he,Nat.cast_add]
      refine (add_le_add hm' hb).trans ?_
      rw [← add_div,div_le_div_iff_of_pos_right (by positivity)]
      linarith
    · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
      exact div_nonneg (sub_nonneg.mpr ha) (by positivity)

theorem sparse_column (hm : 0 < M) (hr : 0 < R)
    (h : ∀ i ∈ S, |(i:ℝ)| ≤ 4*M) :
    ((S.filter fun r => ¬Rich M R S r).card:ℝ) ≤ 9*M/(1000*R) := by
  refine (sparse (a := -(4*M)) (b := 4*M) hr (by linarith)
    (filter_subset _ _) (fun i hi => abs_le.mp (h i (mem_filter.mp hi).1))
    (fun i hi => (mem_filter.mp hi).2)).trans_eq ?_
  ring

end
end
end Collisions.Graph
