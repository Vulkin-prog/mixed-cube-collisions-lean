module

public import MixedCube.ContentSeparation
public import FreeNumerator.Counting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Oriented rational slopes instead of a shortest lattice vector -/

namespace Collisions.Column
open Finset Real Filter Complements Plane Rows Amplification Plane.Columns
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology

variable {ι κ μ : Type*} {S : Finset ι} {f : ι → κ} {g : ι → μ}
  {a b c d p q r s t u v w i j k l m n x y z : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ : ℝ} {e o : ℕ}

variable {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
    {s₁ s₂ t₁ t₂ u₁ u₂ n₁ n₂ : ℤ}

variable {A₁ A₂ Z₁ Z₂ : Point} {h h₁ h₂ : ℕ} {P : Finset Point}

theorem grade_count (hv : Visible X d) (hd : d ≠ 0) (hc : 0 < c)
    (hr : 0 < R) (hh : 0 < h) (hp : ∀ A ∈ P, Dyadic R A ∧ Columns.content A = h ∧ d ∣ c*det A X) :
    (P.card:ℝ) ≤ 2*(1+16*(c:ℝ)*R^2/(h*|(d:ℝ)|)) := by
  have aux (I : Finset Point) (hi : I ⊆ P)
      (hs : ∀ A ∈ I, ∀ B ∈ I, 0 < A.1 ↔ 0 < B.1) :
      (I.card:ℝ) ≤ 1+16*(c:ℝ)*R^2/(h*|(d:ℝ)|) := by
    refine le_trans (packing grade (by positivity : 0 < (h:ℝ)*|(d:ℝ)|/(4*c*R^2))
      (show (0:ℝ) ≤ 4 by norm_num) ?_ ?_) ?_
    · intro A ha B hb
      exact (le_abs_self _).trans ((abs_sub _ _).trans (by
        linarith [(hp A (hi ha)).1.grade_le hr,(hp B (hi hb)).1.grade_le hr]))
    · intro A ha B hb hn
      obtain ⟨hl,he,h₁⟩ := hp A (hi ha)
      obtain ⟨hu,hf,h₂⟩ := hp B (hi hb)
      exact grade_gap hr hc hl hu (fun ht => hn (content_unique (hl.first_ne hr)
        (hu.first_ne hr) (he.trans hf.symm) ht (hs A ha B hb)))
        (congruent_det hv he hf h₁ h₂)
    · rw [div_div_eq_mul_div]
      exact le_of_eq (by ring)
  rw [two_mul]
  refine FreeNumerator.count_or (fun A : Point => 0 < A.1) (aux _ (filter_subset _ _) ?_)
    (aux _ (filter_subset _ _) ?_)
  · intro A ha B hb
    exact iff_of_true (mem_filter.mp ha).2 (mem_filter.mp hb).2
  · intro A ha B hb
    exact iff_of_false (mem_filter.mp ha).2 (mem_filter.mp hb).2

end
end
end Collisions.Column
