module

public import MixedCube.OpeningTriples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # At least half the required edges have a popular pair and a popular triple -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {M N R T : ℝ} {E A : Finset Edge} {r s t l m : ℤ} {e : Edge}

variable {k : Edge}

def chosen (M R T : ℝ) (E : Finset Edge) :=
  (extended M R T E).filter fun e =>
    quota M R T ≤ (support E (extended M R T E) (key E e)).card

theorem extended_sub : extended M R T E ⊆ useful M R T E := filter_subset _ _
theorem chosen_sub : chosen M R T E ⊆ extended M R T E := filter_subset _ _
theorem chosen_useful : chosen M R T E ⊆ useful M R T E :=
  Subset.trans chosen_sub extended_sub
theorem chosen_edges : chosen M R T E ⊆ E :=
  Subset.trans chosen_useful (filter_subset _ _)

theorem lost_key (h : Scale M N R T) (k : Edge) :
    (((extended M R T E \ chosen M R T E).filter fun e => key E e = k).card:ℝ)
      ≤ quota M R T := by
  let A := (extended M R T E \ chosen M R T E).filter fun e => key E e = k
  by_cases hn : A.Nonempty
  · obtain ⟨i,hi⟩ := hn
    obtain ⟨hi,hk⟩ := mem_filter.mp hi
    obtain ⟨he,hb⟩ := mem_sdiff.mp hi
    have hu : ((support E (extended M R T E) k).card:ℝ) < quota M R T := by
      by_contra! hh
      exact hb (mem_filter.mpr ⟨he,by rwa [hk]⟩)
    refine (Nat.cast_le.mpr ?_).trans hu.le
    refine card_le_card_of_injOn diff ?_ ?_
    · exact fun _ hj => diff_mem (mem_sdiff.mp (mem_filter.mp hj).1).1 (mem_filter.mp hj).2
    · exact fun _ hj _ hl => diff_inj (mem_filter.mp hj).2 (mem_filter.mp hl).2
  · change (A.card:ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
    exact h.qp.le

theorem lost_count (h : Scale M N R T) (g : Geometry M E) :
    ((extended M R T E \ chosen M R T E).card:ℝ) ≤ M^2/(10*R) := by
  have ht := h.tp
  have hr := h.rp
  have hm := h.mp
  refine (fibre_sum (key E) (t := keys M R)
    (fun _ hi => (useful_key h g (extended_sub (mem_sdiff.mp hi).1)).1)
    (fun k _ => lost_key h k)).trans ?_
  refine (mul_le_mul_of_nonneg_right (key_card h) h.qp.le).trans ?_
  unfold quota
  field_simp
  linarith [h.big]

theorem chosen_count (h : Scale M N R T) (g : Geometry M E)
    (he : M^2/R ≤ E.card) : M^2/(2*R) ≤ (chosen M R T E).card := by
  have hr := h.rp
  have hh : ((missed M R T E).card:ℝ)+(extended M R T E).card = (useful M R T E).card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show extended M R T E ⊆ useful M R T E from
      extended_sub)
  have hc : ((extended M R T E \ chosen M R T E).card:ℝ)+(chosen M R T E).card =
      (extended M R T E).card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show chosen M R T E ⊆ extended M R T E from
      chosen_sub)
  have hx := useful_bound h g
  have hl := lost_count h g
  have hm := missed_count h g
  field_simp at he hx hl hm ⊢
  linarith [congrArg (· * R) hh,
    congrArg (· * R) hc,sq_nonneg M]

theorem chosen_support (he : e ∈ chosen M R T E) (hk : key E e = k) :
    quota M R T ≤ (support E (chosen M R T E) k).card := by
  have hl : quota M R T ≤ (support E (extended M R T E) k).card := by
    rw [← hk]
    exact (mem_filter.mp he).2
  refine hl.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro i hi
  obtain ⟨hi,hu⟩ := mem_support.mp hi
  exact mem_support.mpr ⟨mem_filter.mpr ⟨hi,by rwa [hu]⟩,hu⟩

end
end
end Collisions.Graph
