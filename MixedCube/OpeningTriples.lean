module

public import MixedCube.OpeningPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Discarding opening edges with no popular extension -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {M N R T : ℝ} {E A : Finset Edge} {r s t l m : ℤ} {e : Edge}

variable {k : Edge}

structure Extension (M R T : ℝ) (E : Finset Edge) (k : Edge) (m l : ℤ) : Prop where
  extra : extra E k m l
  pos : 0 < l
  upper : (l:ℝ) ≤ width M R T
  far : (k.2:ℝ)*width M R T ≤ T^2*R*l

def covers (M R T : ℝ) (E : Finset Edge) (e : Edge) (z : Edge × ℤ) :=
  key E e = z.1 ∧ Extension M R T E z.1 (diff e) z.2

def thirdQuota (M R T : ℝ) := M/(T*R^3)

def extended (M R T : ℝ) (E : Finset Edge) :=
  (useful M R T E).filter fun e =>
    ∃ l, Extension M R T E (key E e) (diff e) l ∧
      thirdQuota M R T ≤ (common E (useful M R T E) (key E e) l).card

theorem extra_key : extra E (key E e) (diff e) l ↔ (e.1+l,e.2) ∈ E := by
  simp [extra,key,diff]

theorem many_extensions (h : Scale M N R T) (g : Geometry M E) (he : e ∈ useful M R T E) :
    width M R T/(4000*R) ≤ ((triples M R T).filter (covers M R T E e)).card := by
  have hk := (useful_key h g he).1
  obtain ⟨_,hr,hw⟩ := mem_filter.mp he
  refine (far_count hr h.rp h.window h.wm (by linarith [h.big]) hw).trans (Nat.cast_le.mpr ?_)
  refine card_le_card_of_injOn (fun y : ℤ => (key E e,y-e.1)) ?_
    (fun _ _ _ _ he => sub_left_inj.mp (Prod.mk.inj he).2)
  intro y hy
  obtain ⟨ha,hf⟩ := mem_filter.mp hy
  obtain ⟨hs,hp,hu⟩ := mem_ahead.mp ha
  have hn : 0 < y-e.1 := sub_pos.mpr hp
  have hb : ((y-e.1:ℤ):ℝ) ≤ width M R T := by rwa [Int.cast_sub]
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hk,Plane.mem_axis.mpr ?_⟩,rfl,
    ⟨extra_key.mpr ?_,hn,hb,?_⟩⟩
  · rw [abs_of_pos (by exact_mod_cast hn)]
    exact hb
  · simpa only [add_sub_cancel] using mem_column.mp hs
  · simpa only [key,Int.cast_sub] using hf

def missed (M R T : ℝ) (E : Finset Edge) := useful M R T E \ extended M R T E

theorem misses (k : Edge) (l : ℤ) :
    (((missed M R T E).filter fun e => covers M R T E e (k,l)).card:ℝ) ≤
      thirdQuota M R T ∨ (missed M R T E).filter (fun e => covers M R T E e (k,l)) = ∅ := by
  let A := (missed M R T E).filter fun e => covers M R T E e (k,l)
  by_cases hn : A.Nonempty
  · obtain ⟨e,he⟩ := hn
    obtain ⟨he,hk,hl⟩ := mem_filter.mp he
    change key E e = k at hk
    obtain ⟨he,hb⟩ := mem_sdiff.mp he
    have hu : ((common E (useful M R T E) k l).card:ℝ) < thirdQuota M R T := by
      by_contra! hh
      apply hb
      refine mem_filter.mpr ⟨he,l,?_⟩
      rw [hk]
      exact ⟨hl,hh⟩
    refine Or.inl (le_trans (Nat.cast_le.mpr ?_) hu.le)
    refine card_le_card_of_injOn diff ?_ ?_
    · intro i hi
      obtain ⟨hi,hj,hs⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨diff_mem (mem_sdiff.mp hi).1 hj,hs.extra⟩
    · exact fun _ hi _ hj => diff_inj (mem_filter.mp hi).2.1 (mem_filter.mp hj).2.1
  · exact Or.inr (not_nonempty_iff_eq_empty.mp hn)

theorem missed_count (h : Scale M N R T) (g : Geometry M E) :
    ((missed M R T E).card:ℝ) ≤ M^2/(10*R) := by
  have hr := h.rp
  have ht := h.tp
  have hm := h.mp
  have hw := h.wp
  have he := witnesses (s := missed M R T E) (covers M R T E)
    (fun _ hi => many_extensions h g (mem_sdiff.mp hi).1)
    (C := thirdQuota M R T) (fun z _ => by
      rcases misses (E := E) (M := M) (R := R) (T := T) z.1 z.2 with hh|hh
      · exact hh
      · rw [Prod.mk.eta] at hh
        rw [hh,card_empty,Nat.cast_zero]
        unfold thirdQuota
        positivity)
  refine le_of_mul_le_mul_right (he.trans ((mul_le_mul_of_nonneg_right
    (triple_card h) (by unfold thirdQuota;positivity)).trans ?_)) (by positivity)
  unfold width thirdQuota
  field_simp
  linarith [h.big]

end
end
end Collisions.Graph
