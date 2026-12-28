module

public import MixedCube.GraphScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Opening an edge in a graph on two intervals -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

abbrev Edge := ℤ × ℤ

/-- Both sides are allowed in the larger signed box. This makes reflection
and exchange of the two sides possible without partitioning the graph. -/
structure Geometry (M : ℝ) (E : Finset Edge) : Prop where
  left : ∀ e ∈ E, |(e.1:ℝ)| ≤ 4*M
  right : ∀ e ∈ E, |(e.2:ℝ)| ≤ 4*M
  size : ∀ e ∈ E, M < (e.2:ℝ)-e.1 ∧ (e.2:ℝ)-e.1 ≤ 2*M

def column (E : Finset Edge) (s : ℤ) := (E.filter fun e => e.2 = s).image Prod.fst

variable {M N R T : ℝ} {E A : Finset Edge} {r s t l m : ℤ} {e : Edge}

@[simp] theorem mem_column : r ∈ column E s ↔ (r,s) ∈ E := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,he,hf⟩ := mem_image.mp h
    obtain ⟨hu,hg⟩ := mem_filter.mp he
    change a = r at hf
    change b = s at hg
    exact hf ▸ hg ▸ hu
  · exact fun h => mem_image.mpr ⟨(r,s),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem size_column (E : Finset Edge) (s : ℤ) :
    (column E s).card = (E.filter fun e => e.2 = s).card := by
  apply card_image_of_injOn
  intro i hi j hj he
  exact Prod.ext he ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

theorem Geometry.sub (g : Geometry M E) (h : A ⊆ E) : Geometry M A :=
  ⟨fun _ hi => g.left _ (h hi),fun _ hi => g.right _ (h hi),fun _ hi => g.size _ (h hi)⟩

theorem Geometry.column_loc (g : Geometry M E) (s : ℤ) :
    ∀ r ∈ column E s, |(r:ℝ)| ≤ 4*M := fun _ h => g.left _ (mem_column.mp h)

theorem Geometry.column_sum (g : Geometry M E) :
    (∑ s ∈ Plane.axis (4*M), ((column E s).card:ℝ)) = E.card := by
  simp_rw [size_column]
  rw [← Nat.cast_sum]
  exact congrArg Nat.cast (card_eq_sum_card_fiberwise
    (f := Prod.snd) (fun e he => Plane.mem_axis.mpr (g.right e he))).symm

theorem Geometry.axis_bound (h : 1 ≤ M) :
    ((Plane.axis (4*M)).card:ℝ) ≤ 12*M :=
  (Plane.axis_size (by linarith : 1 ≤ 4*M)).trans_eq (by ring)

def key (E : Finset Edge) (e : Edge) : Edge := (e.1,gap (column E e.2) e.1)

def useful (M R T : ℝ) (E : Finset Edge) :=
  E.filter fun e => Rich M R (column E e.2) e.1 ∧ weight (column E e.2) e.1 ≤ 100*T

theorem useful_bound (h : Scale M N R T) (g : Geometry M E) :
    99*(E.card:ℝ)/100-12*M*(9*M/(1000*R)) ≤ (useful M R T E).card := by
  have he (s : ℤ) (_ : s ∈ Plane.axis (4*M)) :
      99*((column E s).card:ℝ)/100-9*M/(1000*R) ≤ (column (useful M R T E) s).card := by
    let B := (column E s).filter fun r => ¬Rich M R (column E s) r
    let C := (column E s).filter fun r => 100*T < weight (column E s) r
    have hu := count_rest (s := column E s) (a := column (useful M R T E) s) (b := B ∪ C)
      (by
        intro i hi
        by_cases hr : Rich M R (column E s) i
        · rcases le_or_gt (weight (column E s) i) (100*T) with ht|ht
          · exact Or.inl (mem_column.mpr (mem_filter.mpr ⟨mem_column.mp hi,hr,ht⟩))
          · exact Or.inr (mem_union_right _ (mem_filter.mpr ⟨hi,ht⟩))
        · exact Or.inr (mem_union_left _ (mem_filter.mpr ⟨hi,hr⟩)))
    have hh := Nat.cast_le (α := ℝ) |>.mpr (card_union_le B C)
    rw [Nat.cast_add] at hh
    have hb : (B.card:ℝ) ≤ 9*M/(1000*R) := sparse_column h.mp h.rp (g.column_loc s)
    have hc : (C.card:ℝ) ≤ (column E s).card/100 := heavy_bound h.m1 h.tp h.log (g.column_loc s)
    linarith
  have hh := sum_le_sum he
  rw [sum_sub_distrib,← sum_div,← mul_sum,g.column_sum,sum_const,nsmul_eq_mul,
    (g.sub (show useful M R T E ⊆ E from filter_subset _ _)).column_sum] at hh
  have hr := h.rp
  have hm := h.mp
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
    (Geometry.axis_bound h.m1) (by positivity)) _) hh

end
end
end Collisions.Graph
