module

public import MixedCube.MarkedPieces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Removing all diagonal pairs while keeping the square of the density -/

namespace Collisions.Labels
open Finset Complements Graph Pairs
open scoped Classical

@[expose] public section
noncomputable section

variable {M N R T b : ℝ} {S : Finset ℤ} {E F : Finset Edge} {p d : ℕ}
  {f g : ℤ → ℝ} {Q : Edge → ℕ} {i w : ℚ} {e : Edge}


def offDiag (S : Finset ℤ) (g : ℤ → ℝ) :=
  (equalPairs S g).filter fun z => z.1 ≠ z.2

theorem diagonal (S : Finset ℤ) (g : ℤ → ℝ) :
    ((equalPairs S g).card:ℝ) ≤ (offDiag S g).card+(S.card:ℝ) := by
  let D := S.image fun s => (s,s)
  refine le_trans (b := ((offDiag S g).card:ℝ)+D.card) (count_rest ?_)
    (add_le_add le_rfl (Nat.cast_le.mpr card_image_le))
  rintro ⟨s,t⟩ h
  by_cases hh : s = t
  · subst t
    exact Or.inr (mem_image.mpr ⟨s,(mem_product.mp (mem_filter.mp h).1).1,rfl⟩)
  · exact Or.inl (mem_filter.mpr ⟨h,hh⟩)

def goalSize (M R T : ℝ) := M^2/(T^14*R^2)

theorem below_goal (h : Scale M N R T) : 12*M ≤ goalSize M R T := by
  have hr := h.rp;have ht := h.tp;have hm := h.mp
  unfold goalSize
  field_simp
  exact h.mB (by norm_num) (by decide) (by decide)

theorem force_energy (h : Scale M N R T) {V : ℝ}
    (hu : (M^2/(4*R))^2 ≤ 12*M*(T^13*(M*V+3*M^3/(T^32*R^2)))) :
    2*goalSize M R T ≤ V := by
  have hr := h.rp;have ht := h.tp;have hm := h.mp
  have hh : 3*M^3/(T^32*R^2) ≤ M*goalSize M R T := by
    unfold goalSize
    field_simp
    linarith [h.big,le_self_pow₀ h.one (by decide : (18:ℕ) ≠ 0)]
  by_contra! hlt
  have he : (M^2/(4*R))^2 < 12*M*(T^13*(M*(2*goalSize M R T)+M*goalSize M R T)) :=
    hu.trans_lt (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left hlt hm) hh) (by positivity)) (by positivity))
  unfold goalSize at he
  field_simp at he
  linarith [h.big]

end
end
end Collisions.Labels
