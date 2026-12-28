module

public import MixedCube.OrientSquare
public import MixedCube.DoubleAnnihilator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Fourier energy pays for all fibres after the sign choice -/

namespace Collisions.Local
open Finset Complements LocalCube Sampling.Cubes Spectrum Shifts
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate

variable {q d i : ℕ} [NeZero q] {x y z h k b c : ZMod q}
  {F : ZMod q → ℂ} {ν : ℝ} {S : Finset (ZMod q)}


theorem good_mass (hm : ∀ x y, F (x*y) = F x * F y) (d t : ZMod q) :
    (∑ h : ZMod q with parabola d h = t, good F h (h+d)) ≤
      q.divisors.card * cost d * ‖test F (parabola d) t‖^2 := by
  let S := univ.filter (fun h => parabola d h = t)
  have hc := cost_nn d
  by_cases hh : ∃ h ∈ S, cost (h+(h+d)) ≤ cost d
  · obtain ⟨h,h₀,he⟩ := hh
    have hu := (mem_filter.mp h₀).2
    have hx := (fibre_cost h d).trans (mul_le_mul_of_nonneg_left he (by positivity))
    rw [hu,countAt,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hx
    refine le_trans (sum_le_sum (g := fun _ => ‖test F (parabola d) t‖^2) ?_) ?_
    · intro z hz
      rw [good,shifted_parabola hm,(mem_filter.mp hz).2]
      split <;> first | exact le_rfl | positivity
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  · push Not at hh
    refine (sum_eq_zero (fun h hz => ?_)).trans_le (by positivity)
    rw [good,add_sub_cancel_left,ite_eq_right (not_le_of_gt (hh h hz))]

theorem fixed_orientation (hv : UnitBound F) (hm : ∀ x y, F (x*y) = F x * F y)
    (hp : ∀ ξ, ‖ft F ξ‖ ≤ ν) (d : ZMod q) :
    (𝔼 h, good F h (h+d)) ≤ cost d*(2*q.divisors.card^2*ν^2:ℝ) := by
  have hc := cost_nn d
  have hs : (𝔼 h, good F h (h+d)) ≤ q.divisors.card*cost d*𝔼 t, ‖test F (parabola d) t‖^2 := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,← mul_div_assoc,
      ← sum_fiberwise _ (parabola d),mul_sum]
    exact div_le_div_of_nonneg_right (sum_le_sum fun t _ => good_mass hm d t) (by positivity)
  refine hs.trans ((mul_le_mul_of_nonneg_left ((test_energy hv hp _).trans
    (mul_le_mul_of_nonneg_left (uniform_collisions d) (sq_nonneg _))) (by positivity)).trans_eq ?_)
  ring

end
end
end Collisions.Local
