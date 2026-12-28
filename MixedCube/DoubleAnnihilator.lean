module

public import MixedCube.ZeroFibres
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Two-to-one doubling and uniform collision energy at every shift -/

namespace Collisions.Local
open Finset Complements LocalCube Sampling.Cubes Spectrum Shifts
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate

variable {q d i : ℕ} [NeZero q] {x y z h k b c : ZMod q}
  {F : ZMod q → ℂ} {ν : ℝ} {S : Finset (ZMod q)}


theorem double_cost (q : ℕ) [NeZero q] : cost (2:ZMod q) ≤ 2 := by
  let f (z : ZMod q) := 2*z.val/q
  have hh (z : ZMod q) (hz : z ∈ annihilator 2) : f z*q = 2*z.val := by
    refine Nat.div_mul_cancel ((ZMod.natCast_eq_zero_iff _ _).mp ?_)
    simpa only [Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_zmod_val] using
      (show (2:ZMod q)*z = 0 from (mem_filter.mp hz).2)
  have hc : #(annihilator (2:ZMod q)) ≤ (range 2).card := by
    refine card_le_card_of_injOn f (fun z hz => mem_range.mpr ?_) ?_
    · apply lt_of_mul_lt_mul_right _ (Nat.zero_le q)
      rw [hh z hz]
      exact Nat.mul_lt_mul_of_pos_left z.val_lt (by decide)
    · intro z hz w hw he
      apply ZMod.val_injective
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
        (by rw [← hh z hz,← hh w hw,he])
  rw [card_range] at hc
  unfold cost
  exact_mod_cast hc

theorem doubled (x : ZMod q) : cost (x*2) ≤ cost x * 2 := by
  refine fibre_sum (fun z : ZMod q => 2*z) (t := annihilator x) ?_ ?_
  · intro y hy
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← mul_assoc]
    exact (mem_filter.mp hy).2
  · intro y _
    refine le_trans (translate_bound 2 ?_) (double_cost q)
    intro a ha b hb
    rw [mul_sub,(mem_filter.mp ha).2,(mem_filter.mp hb).2,sub_self]

theorem fixed_gap (x d : ZMod q) :
    (∑ h, if parabola d (h+x) = parabola d h then (1:ℝ) else 0) ≤ cost x*2 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  refine le_trans (translate_bound (x*2) ?_) (doubled x)
  intro a ha b hb
  have he := (mem_filter.mp ha).2
  have hf := (mem_filter.mp hb).2
  unfold parabola at he hf
  linear_combination he - hf

theorem uniform_collisions (d : ZMod q) :
    collisions (parabola d) ≤ q.divisors.card*2 := by
  have hh (h : ZMod q) :
      (∑ z, if parabola d z = parabola d h then (1:ℝ) else 0) =
      ∑ x, if parabola d (h+x) = parabola d h then (1:ℝ) else 0 :=
    (Fintype.sum_equiv (Equiv.addLeft h) _ _ (fun x => rfl)).symm
  rw [collisions_eq]
  simp_rw [hh]
  rw [Fintype.expect_eq_sum_div_card,sum_comm]
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun x _ => fixed_gap x d))
    (by positivity)).trans ?_
  rw [← sum_mul,mul_div_right_comm,← Fintype.expect_eq_sum_div_card]
  exact mul_le_mul_of_nonneg_right (incidence_le q) (by norm_num)

end
end
end Collisions.Local
