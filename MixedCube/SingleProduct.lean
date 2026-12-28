module

public import MixedCube.MarkedPieces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # At least a quarter of the target edge mass has one product -/

namespace Collisions.Labels
open Finset Complements Graph Pairs
open scoped Classical

@[expose] public section
noncomputable section

namespace Stage

variable {M N R T b : ℝ} {S : Finset ℤ} {E F : Finset Edge} {p d : ℕ}
  {f g : ℤ → ℝ} {Q : Edge → ℕ} {i w : ℚ} {e : Edge}

variable (h : Stage M N R T b f g E Q S p)
include h

theorem sum_discarded (he : e ∈ chosen M R T E)
    (hmin : ∀ a ∈ chosen M R T E, (product E Q b e).den ≤ (product E Q b a).den)
    (hs : F ⊆ chosen M R T E) (hw : ∀ a ∈ F, product E Q b a ≠ product E Q b e) :
    ∑ i ∈ F.image (product E Q b), 1/(i.den:ℝ) ≤ T*(12*allowance R T/N) := by
  have ht := h.scale.tp;have hr := h.scale.rp
  refine discarded_sum h.scale.budget h.scale.np (by unfold allowance;positivity)
    (h.admissible he).2 ?_
  intro i hi
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  have hh := h.admissible (hs ha)
  exact ⟨hh.2,hmin a (hs ha),hw a ha,hh.1.trans (limits_upper h.scale)⟩

theorem few (hl : T^64*R^9 ≤ M) (hs : F ⊆ chosen M R T E)
    (hw : ∑ i ∈ F.image (product E Q b), 1/(i.den:ℝ) ≤ T*(12*allowance R T/N)) :
    (F.card:ℝ) ≤ M^2/(4*R) := by
  have ht := h.scale.tp; have hr := h.scale.rp; have hm := h.scale.mp; have hn := h.scale.np
  have hh := sum_le_sum fun i hi => h.large_moment hs hl (i := i) hi
  rw [← mul_sum] at hh
  have hh' := hh.trans (mul_le_mul_of_nonneg_left hw (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  refine (sparse_cauchy (h.geo.sub (hs.trans chosen_edges)) (product E Q b)).trans ?_
  refine (mul_le_mul_of_nonneg_left hh' (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (h.sparse_rows hs) (by unfold allowance; positivity)).trans ?_
  unfold allowance
  field_simp
  have hu := h.scale.nB (by norm_num : (921600000:ℝ) ≤ 10^24)
    (by decide : 23 < 2048) (by decide : 9 ≤ 10)
  linarith

theorem dominant :
    ∃ i : ℚ, (i.den:ℝ) ≤ caps R T ∧ (M ≤ T^64*R^9 → (i.den:ℝ) ≤ T^6*R^4) ∧
      M^2/(4*R) ≤ (piece (chosen M R T E) (product E Q b) i).card := by
  let U := chosen M R T E
  let u := product E Q b
  obtain ⟨e,he,hmin⟩ := U.exists_min_image (fun a => (u a).den) h.toOpenData.has_edge
  refine ⟨u e,(h.admissible he).1,fun hs => h.toOpenData.common_den hs he,?_⟩
  let F := discard U u (u e)
  have hs : F ⊆ U := filter_subset _ _
  have hw (a : Edge) (ha : a ∈ F) : u a ≠ u e := (mem_filter.mp ha).2
  have hh : (F.card:ℝ) ≤ M^2/(4*R) := by
    rcases le_total M (T^64*R^9) with hl | hl
    · have h0 : F = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha =>
        hw a ha (h.toOpenData.agree hl he a (hs ha))
      rw [h0,card_empty,Nat.cast_zero]; have := h.scale.rp;positivity
    · exact h.few hl hs (h.sum_discarded he hmin hs hw)
  have hc : (U.card:ℝ) ≤ (piece U u (u e)).card + (F.card:ℝ) := by
    apply count_rest
    intro a ha
    by_cases hz : u a = u e
    · exact Or.inl (mem_filter.mpr ⟨ha,hz⟩)
    · exact Or.inr (mem_filter.mpr ⟨ha,hz⟩)
  have hu : M^2/(2*R) ≤ U.card := h.toOpenData.total
  rw [show M^2/(2*R)=2*(M^2/(4*R)) by ring] at hu
  change _ ≤ ((piece U u (u e)).card:ℝ)
  linarith

end Stage

end
end
end Collisions.Labels
