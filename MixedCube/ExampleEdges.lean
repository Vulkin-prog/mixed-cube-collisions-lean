module

public import MixedCube.ExamplePairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A graph with the density and pair count of the extremal example -/

namespace Collisions.Sharp
open Finset Real Filter Complements.Rows Graph Pairs Labels
open scoped Classical

@[expose] public section
noncomputable section

variable {x y k L : ℤ} {t : ℕ}

/-- Vertices on the integer interval (0,4M], M = t^12. -/
def right (t : ℕ) := Ioc (0:ℤ) (4*t^12)

/-- Consecutive positive multiples of t after M give the permitted differences. -/
def sample (t : ℕ) := Ioc (0:ℤ) (t^12) ×ˢ Ioc (0:ℤ) (t^11)

def join (t : ℕ) (e : Edge) : Edge := (e.1,e.1+(t:ℤ)^12+e.2*t)

def graph (t : ℕ) := (sample t).image (join t)

theorem graph_count (ht : 0 < t) : (graph t).card = t^23 := by
  have hp : (t:ℤ) ≠ 0 := by positivity
  have h : Function.Injective (join t) := by
    rintro ⟨x,i⟩ ⟨y,j⟩ he
    obtain ⟨rfl,h⟩ : x = y ∧ x+(t:ℤ)^12+i*t = y+(t:ℤ)^12+j*t := Prod.mk.inj he
    exact Prod.ext rfl (mul_right_cancel₀ hp (add_left_cancel h))
  rw [graph,card_image_of_injective _ h,sample,card_product,Int.card_Ioc,Int.card_Ioc]
  simp only [sub_zero,Int.toNat_pow_of_nonneg (Int.natCast_nonneg t),Int.toNat_natCast]
  ring

theorem pair_count (ht : 0 < t) :
    (offDiag (right t) (label (t^2))).card + 4*t^12 = 16*t^22 := by
  have h : (right t).card = 4*t^12 := by
    rw [right,Int.card_Ioc,sub_zero]
    exact_mod_cast Int.toNat_natCast (4*t^12)
  have he : 4*(t:ℤ)^12 = 4*t^10*t^2 := by ring
  have hk := periodic_bij (by positivity : 0 < (t:ℤ)^2) (4*t^10)
  rw [card_product,← he] at hk
  change (equalPairs (right t) (label (t^2))).card =
    (right t).card*(Ico (0:ℤ) (4*t^10)).card at hk
  rw [← h,off_diagonal,hk,h,Int.card_Ico,sub_zero]
  have h₁ : (4*(t:ℤ)^10).toNat = 4*t^10 := by exact_mod_cast Int.toNat_natCast (4*t^10)
  rw [h₁]
  ring

theorem graph_box {e : Edge} (he : e ∈ graph t) :
    0 < e.1 ∧ e.1 ≤ (t:ℤ)^12 ∧ e.2 ∈ right t ∧
    (t:ℤ)^12 < e.2-e.1 ∧ e.2-e.1 ≤ 2*(t:ℤ)^12 := by
  obtain ⟨⟨x,i⟩,h,rfl⟩ := mem_image.mp he
  simp only [sample,mem_product,mem_Ioc] at h
  have hi := mul_le_mul_of_nonneg_right h.2.2 (Int.natCast_nonneg t)
  rw [← pow_succ] at hi
  change i*(t:ℤ) ≤ (t:ℤ)^12 at hi
  have hp : (0:ℤ) < t := by
    by_contra! h₁
    have := show t = 0 by omega
    subst t
    norm_num at h
    omega
  have h₁ := mul_pos h.2.1 hp
  simp only [join,right,mem_Ioc]
  omega

theorem edge_label (ht : 0 < t) {e : Edge} (he : e ∈ graph t) :
    Near (((e.2:ℝ)-e.1)*(label (t^2) e.2-label (t^2) e.1)) 0 := by
  obtain ⟨⟨x,i⟩,_,rfl⟩ := mem_image.mp he
  refine ⟨((t:ℤ)^11+i)^2,?_⟩
  simp only [join,label]
  push_cast
  refine le_of_eq (abs_eq_zero.mpr ?_)
  field_simp
  ring

end
end
end Collisions.Sharp
