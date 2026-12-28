module

public import MixedCube.OpenGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Opening pairs, their possible third vertices and their supports -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {M N R T : ℝ} {E A : Finset Edge} {r s t l m : ℤ} {e : Edge}

variable {k : Edge}

def diff (e : Edge) : ℤ := e.2-e.1

def keys (M R : ℝ) := Plane.axis (4*M) ×ˢ Plane.axis (100000*R)

def triples (M R T : ℝ) := keys M R ×ˢ Plane.axis (width M R T)

def support (E A : Finset Edge) (k : Edge) :=
  (A.filter fun e => key E e = k).image diff

def extra (E : Finset Edge) (k : Edge) (m l : ℤ) := (k.1+l,k.1+m) ∈ E

def common (E A : Finset Edge) (k : Edge) (l : ℤ) :=
  (support E A k).filter fun m => extra E k m l

theorem mem_support : m ∈ support E A k ↔
    (k.1,k.1+m) ∈ A ∧ key E (k.1,k.1+m) = k := by
  constructor
  · intro hm
    obtain ⟨e,he,rfl⟩ := mem_image.mp hm
    obtain ⟨ha,rfl⟩ := mem_filter.mp he
    simpa [key,diff] using (show e ∈ A ∧ key E e = key E e from ⟨ha,rfl⟩)
  · rintro ⟨ha,he⟩
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨ha,he⟩,by simp [diff]⟩

theorem diff_mem (he : e ∈ A) (hk : key E e = k) : diff e ∈ support E A k :=
  mem_image.mpr ⟨_,mem_filter.mpr ⟨he,hk⟩,rfl⟩

theorem key_fst (hk : key E e = k) : e.1 = k.1 := by rw [← hk];rfl

theorem diff_inj {i j : Edge} (hi : key E i = k) (hj : key E j = k) (he : diff i = diff j) :
    i = j := by
  have hh := (key_fst hi).trans (key_fst hj).symm
  unfold diff at he
  exact Prod.ext hh (by omega)

theorem key_card (h : Scale M N R T) : ((keys M R).card:ℝ) ≤ 4*10^6*M*R := by
  rw [keys,card_product,Nat.cast_mul]
  have hr := h.rp
  exact (mul_le_mul (Geometry.axis_bound h.m1)
    (Plane.axis_size (by linarith [h.density] : 1 ≤ 100000*R))
      (by positivity) (by have := h.mp; positivity)).trans (by nlinarith [mul_pos h.mp hr])

theorem triple_card (h : Scale M N R T) :
    ((triples M R T).card:ℝ) ≤ 12*10^6*M*R*width M R T := by
  rw [triples,card_product,Nat.cast_mul]
  have hr := h.rp
  have hm := h.mp
  exact (mul_le_mul (key_card h) (Plane.axis_size (by linarith [h.window,h.density]))
    (by positivity) (by positivity)).trans_eq (by ring)

theorem useful_key (h : Scale M N R T) (g : Geometry M E) (he : e ∈ useful M R T E) :
    key E e ∈ keys M R ∧ 0 < (key E e).2 ∧ (e.1+(key E e).2,e.2) ∈ E := by
  obtain ⟨ha,hr,_⟩ := mem_filter.mp he
  obtain ⟨hp,hs,hu⟩ := hr.next h.rp h.long
  exact ⟨mem_product.mpr ⟨Plane.mem_axis.mpr (g.left e ha),
    Plane.mem_axis.mpr (by simpa only [key,abs_of_pos (by exact_mod_cast hp : 0 < (gap (column E e.2) e.1:ℝ))] using hu)⟩,hp,mem_column.mp hs⟩

theorem ext_size (g : Geometry M E) (he : extra E k m l) :
    M < (m:ℝ)-l ∧ (m:ℝ)-l ≤ 2*M := by
  have h := g.size _ he
  simpa only [Int.cast_add,add_sub_add_left_eq_sub] using h

end
end
end Collisions.Graph
