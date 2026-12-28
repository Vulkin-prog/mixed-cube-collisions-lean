module

public import MixedCube.CellRounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The counting alternative for popular cells and the remaining labels -/

namespace Collisions.Labels
open Finset Complements Graph Pairs Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {M N R T b : ℝ} {S : Finset ℤ} {E F : Finset Edge} {p d : ℕ}
  {f g : ℤ → ℝ} {Q : Edge → ℕ} {i w : ℚ} {e : Edge}

variable {X ε δ γ ρ L : ℝ} {a : ℝ} {W : Finset ℝ}


def canonical (g : ℤ → ℝ) (s : ℤ) := Int.fract (g s)

def freq (S : Finset ℤ) (g : ℤ → ℝ) (a : ℝ) :=
  ((S.filter fun s => canonical g s = a).card:ℝ)

def heavy (S : Finset ℤ) (g : ℤ → ℝ) (L : ℝ) :=
  (S.image (canonical g)).filter fun a => L ≤ freq S g a

def light (S : Finset ℤ) (g : ℤ → ℝ) (L : ℝ) :=
  S.filter fun s => canonical g s ∉ heavy S g L

theorem heavy_bound (S : Finset ℤ) (g : ℤ → ℝ) (L : ℝ) :
    (heavy S g L).card*L ≤ S.card := by
  refine (weighted_filter _ _ (freq S g) (fun _ _ => Nat.cast_nonneg _)
    (fun _ _ h => h)).trans_eq ?_
  unfold freq
  rw [← Nat.cast_sum]
  exact congrArg Nat.cast (card_eq_sum_card_fiberwise
    (f := canonical g) (fun _ hs => mem_image_of_mem _ hs)).symm

theorem light_bound (S : Finset ℤ) (g : ℤ → ℝ) (L : ℝ) :
    ((offDiag (light S g L) g).card:ℝ) ≤ (light S g L).card*L := by
  let U := light S g L
  refine le_trans (Nat.cast_le.mpr (card_le_card (filter_subset _ (equalPairs U g)))) ?_
  rw [equalPairs,count_filter,sum_product]
  have hh (s : ℤ) (hs : s ∈ U) :
      ∑ t ∈ U, (if Same (g s) (g t) then (1:ℝ) else 0) ≤ L := by
    obtain ⟨he,hf⟩ := mem_filter.mp hs
    have hu : freq S g (canonical g s) ≤ L := le_of_not_gt fun h =>
      hf (mem_filter.mpr ⟨mem_image_of_mem _ he,h.le⟩)
    rw [sum_boole]
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hu
    intro t ht
    obtain ⟨ht,hh⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨(mem_filter.mp ht).1,(Int.fract_eq_fract.mpr hh).symm⟩
  exact (sum_le_sum hh).trans_eq (by simp [U])

theorem heavy_card (hm : 1 ≤ M) (hx : 0 < X) (hr : 0 < ρ) (δ : ℝ) (g : ℤ → ℝ) :
    ((heavy (Plane.axis (4*M)) g (3*ρ^2*M/X^δ)).card:ℝ) ≤ 4*X^δ/ρ^2 := by
  have hm' := zero_lt_one.trans_le hm
  have hh := (heavy_bound (Plane.axis (4*M)) g (3*ρ^2*M/X^δ)).trans (Geometry.axis_bound hm)
  field_simp at hh ⊢
  linarith

end
end
end Collisions.Labels
