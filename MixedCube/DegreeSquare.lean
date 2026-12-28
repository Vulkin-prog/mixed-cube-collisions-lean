module

public import MixedCube.LayerGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Double counting common neighbours and orienting the unequal endpoints -/

namespace Collisions.Pairs
open Finset Complements Graph
open scoped Classical

@[expose] public section
noncomputable section

def deg (E : Finset Edge) (r : ℤ) := ((E.filter fun e => e.1 = r).card:ℝ)
def moment (M : ℝ) (E : Finset Edge) := ∑ r ∈ Plane.axis (4*M), (deg E r)^2

variable {M : ℝ} {S : Finset ℤ} {E : Finset Edge}

theorem deg_nonneg (E : Finset Edge) (r : ℤ) : 0 ≤ deg E r := Nat.cast_nonneg _

theorem deg_sum (h : Geometry M E) :
    ∑ r ∈ Plane.axis (4*M), deg E r = E.card := by
  unfold deg
  rw [← Nat.cast_sum]
  exact congrArg Nat.cast (card_eq_sum_card_fiberwise
    (f := Prod.fst) (fun e he => Plane.mem_axis.mpr (h.left e he))).symm

theorem deg_right (h : ∀ e ∈ E, e.2 ∈ S) (r : ℤ) :
    deg E r = ∑ s ∈ S, if (r,s) ∈ E then (1:ℝ) else 0 := by
  rw [deg,sum_boole]
  congr 1
  apply card_bij' (fun e _ => e.2) (fun s _ => (r,s))
  · intro e he
    obtain ⟨he,hf⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨h _ he,by rw [← hf]; exact he⟩
  · intro e he
    exact Prod.ext (mem_filter.mp he).2.symm rfl
  · intro s _; rfl
  · intro s hs
    exact mem_filter.mpr ⟨(mem_filter.mp hs).2,rfl⟩

theorem upper_triangle (S : Finset ℤ) (f : ℤ → ℤ → ℝ)
    (h : ∀ a b, f a b = f b a) :
    ∑ s ∈ S, ∑ t ∈ S, f s t =
      (∑ s ∈ S, f s s)+2*∑ s ∈ S, ∑ t ∈ S with s < t, f s t := by
  have he (s : ℤ) (hs : s ∈ S) :
      ∑ t ∈ S, f s t = f s s + (∑ t ∈ S with s < t, f s t) +
        ∑ t ∈ S with t < s, f t s := by
    conv_rhs =>
      lhs; lhs; rw [← sum_ite_eq_of_mem S s (f s) hs]
    rw [sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rcases lt_trichotomy s t with hl|rfl|hl
    · simp [hl,hl.ne,hl.not_gt]
    · simp
    · simp [hl,hl.ne',hl.not_gt,h t s]
  rw [sum_congr rfl he,sum_add_distrib,sum_add_distrib,two_mul,← add_assoc]
  simp_rw [sum_filter]
  congr 1
  rw [sum_comm]

namespace Sheet
variable {d : ℕ} (C : Sheet d)

theorem path_square :
    moment C.M C.E = ∑ s ∈ C.S, ∑ t ∈ C.S, ((C.paths s t).card:ℝ) := by
  have hp (s t : ℤ) : C.paths s t = (Plane.axis (4*C.M)).filter
      (fun r => (r,s) ∈ C.E ∧ (r,t) ∈ C.E) := by
    ext r
    rw [C.mem_paths,mem_filter]
    exact ⟨fun h => ⟨Plane.mem_axis.mpr (C.geo.left _ h.1),h⟩,And.right⟩
  simp only [moment,deg_right C.right,sq,sum_mul_sum,hp,count_filter]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun r _ => ?_
  split_ifs <;> simp_all

theorem paths_split :
    moment C.M C.E = (C.E.card:ℝ) +
      2*∑ s ∈ C.S, ∑ t ∈ C.S with s < t, ((C.paths s t).card:ℝ) := by
  rw [C.path_square,upper_triangle C.S (fun s t => ((C.paths s t).card:ℝ))
    (fun s t => by simp [paths,inter_comm])]
  congr 1
  simp only [paths,inter_self,size_column,← Nat.cast_sum]
  exact congrArg Nat.cast (card_eq_sum_card_fiberwise (f := Prod.snd) C.right).symm

end Sheet

end
end
end Collisions.Pairs
