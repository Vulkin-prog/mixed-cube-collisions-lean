module

public import MixedCube.GridLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Exact pair count for a periodic sequence of circle labels -/

namespace Collisions.Sharp
open Finset Real Filter Complements.Rows Graph Pairs Labels
open scoped Classical

@[expose] public section
noncomputable section

variable {x y k L : ℤ} {t : ℕ}

def label (k x : ℤ) := (x:ℝ)/k

theorem same_label (hk : 0 < k) :
    Same (label k x) (label k y) ↔ x ≡ y [ZMOD k] := by
  rw [Int.modEq_iff_dvd]
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  unfold Same label
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨-z,?_⟩
    rw [← sub_div,div_eq_iff hp.ne'] at hz
    norm_cast at hz
    linarith
  rintro ⟨z,hz⟩
  refine ⟨-z,?_⟩
  rw [← sub_div,div_eq_iff hp.ne']
  have hh : (y:ℝ)-x = k*(z:ℝ) := by exact_mod_cast hz
  push_cast
  linarith

theorem periodic_bij (hk : 0 < k) (L : ℤ) :
    (equalPairs (Ioc 0 (L*k)) (label k)).card =
      (Ioc 0 (L*k) ×ˢ Ico 0 L).card := by
  symm
  refine card_bij (fun z _ => (z.1,1+(z.1-1)%k + k*z.2)) ?_ ?_ ?_
  · rintro ⟨x,i⟩ hi
    obtain ⟨hx,hi⟩ := mem_product.mp hi
    obtain ⟨hi,hl⟩ := mem_Ico.mp hi
    have h₀ := Int.emod_nonneg (x-1) hk.ne'
    have h₁ := Int.emod_lt_of_pos (x-1) hk
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_Ioc.mpr ⟨?_,?_⟩⟩,(same_label hk).mpr ?_⟩
    · dsimp; nlinarith
    · dsimp; nlinarith [mul_le_mul_of_nonneg_left (show i+1 ≤ L by omega) hk.le]
    · rw [Int.modEq_iff_dvd]
      exact ⟨i-(x-1)/k,by dsimp;linarith [Int.emod_add_mul_ediv (x-1) k]⟩
  · rintro ⟨x,i⟩ _ ⟨y,j⟩ _ he
    change (x,1+(x-1)%k+k*i) = (y,1+(y-1)%k+k*j) at he
    obtain ⟨rfl,h⟩ := Prod.mk.inj he
    rw [mul_left_cancel₀ hk.ne' (add_left_cancel h)]
  rintro ⟨x,y⟩ h
  obtain ⟨hz,he⟩ := mem_filter.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  obtain ⟨hy₀,hy₁⟩ := mem_Ioc.mp hy
  have he' : (x-1)%k = (y-1)%k := ((same_label hk).mp he).sub_right 1
  refine ⟨(x,(y-1)/k),mem_product.mpr ⟨hx,mem_Ico.mpr ⟨Int.ediv_nonneg
    (by dsimp at hy₀;omega) hk.le,Int.ediv_lt_of_lt_mul hk (by dsimp at hy₁;omega)⟩⟩,?_⟩
  dsimp
  rw [he']
  exact Prod.ext rfl (by dsimp;linarith [Int.emod_add_mul_ediv (y-1) k])

theorem off_diagonal (S : Finset ℤ) (g : ℤ → ℝ) :
    (offDiag S g).card+S.card = (equalPairs S g).card := by
  have he : ((equalPairs S g).filter fun z => ¬ z.1 ≠ z.2) = S.image (fun z => (z,z)) := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨h,h'⟩ := mem_filter.mp h
      have hh : x = y := not_not.mp h'
      subst y
      exact mem_image.mpr ⟨x,(mem_product.mp (mem_filter.mp h).1).1,rfl⟩
    intro h
    obtain ⟨z,hz,hz'⟩ := mem_image.mp h
    rw [← hz']
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hz,hz⟩,
      ⟨0,by simp⟩⟩,not_not.mpr rfl⟩
  have h := card_filter_add_card_filter_not (s:=equalPairs S g) (fun z => z.1 ≠ z.2)
  rw [he,card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)] at h
  exact h

end
end
end Collisions.Sharp
