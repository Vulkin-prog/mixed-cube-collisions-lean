module

public import MixedCube.CommonValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Summing over the gaps to sharpen the denominator of the common value -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

def containers (M R : ℝ) := Plane.axis (4*M) ×ˢ lengths (100000*R)

variable {M N R T b Δ : ℝ} {S : Finset ℤ}
  {E A : Finset Edge} {r s t l m a c : ℤ} {q d : ℕ} {e k : Edge} {f g : ℤ → ℝ}
variable {Q : Edge → ℕ}

namespace OpenData
variable (h : OpenData M N R T b f g E Q)
include h

theorem belongs (he : e ∈ chosen M R T E) : key E e ∈ containers M R := by
  obtain ⟨hk,ht,_⟩ := useful_key h.scale h.geo (chosen_useful he)
  obtain ⟨hr,hu⟩ := mem_product.mp hk
  exact mem_product.mpr ⟨hr,mem_lengths.mpr ⟨ht,(le_abs_self _).trans (Plane.mem_axis.mp hu)⟩⟩

theorem one_row (hm : M ≤ T^64*R^9) (he : e ∈ chosen M R T E) (k : Edge) :
    (((chosen M R T E).filter fun z => key E z = k).card:ℝ) *
      Real.sqrt (value Q b (key E e)).den ≤
      4*T*M*(k.2.natAbs.gcd (value Q b (key E e)).den:ℝ) := by
  by_cases hn : ((chosen M R T E).filter fun z => key E z = k).Nonempty
  · obtain ⟨z,hz⟩ := hn
    obtain ⟨hz1,hz2⟩ := mem_filter.mp hz
    rw [← hz2,← h.agree hm he z hz1]
    exact h.rows _
  · have ht := h.scale.tp
    have hx := h.scale.mp
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,zero_mul]
    positivity

theorem row_sum (hm : M ≤ T^64*R^9) (he : e ∈ chosen M R T E) :
    ((chosen M R T E).card:ℝ)*Real.sqrt (value Q b (key E e)).den ≤
      12*M*(4*T*M*(T*(100000*R))) := by
  have ht := h.scale.tp
  have hr := h.scale.rp
  have hx := h.scale.mp
  let d := (value Q b (key E e)).den
  have hd : 0 < d := Rat.den_pos _
  have hh := sum_le_sum (s := containers M R) (fun k _ => h.one_row hm he k)
  rw [← sum_mul,← Nat.cast_sum,← card_eq_sum_card_fiberwise
    (s := chosen M R T E) (t := containers M R) (f := key E)
    (fun _ hz => h.belongs hz)] at hh
  refine hh.trans ?_
  rw [containers,sum_product]
  have hu : ∑ i ∈ lengths (100000*R), (Nat.gcd i.natAbs d:ℝ) ≤ T*(100000*R) :=
    (sum_gcd hd (by positivity)).trans (mul_le_mul_of_nonneg_right (h.tau he) (by positivity))
  dsimp only
  rw [sum_const,nsmul_eq_mul,← mul_sum]
  exact mul_le_mul (Geometry.axis_bound h.scale.m1)
    (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity) (by positivity)

theorem common_den (hm : M ≤ T^64*R^9) (he : e ∈ chosen M R T E) :
    ((value Q b (key E e)).den:ℝ) ≤ T^6*R^4 := by
  have hr := h.scale.rp
  have ht := h.scale.tp
  have hx := h.scale.mp
  have hh := (mul_le_mul_of_nonneg_right h.total (Real.sqrt_nonneg _)).trans (h.row_sum hm he)
  have he' : Real.sqrt (value Q b (key E e)).den ≤ T^3*R^2 := by
    field_simp at hh
    refine hh.trans ?_
    field_simp
    linarith [h.scale.big]
  have hu := pow_le_pow_left₀ (Real.sqrt_nonneg _) he' 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hu
  exact hu.trans_eq (by ring)

end OpenData

end
end
end Collisions.Graph
