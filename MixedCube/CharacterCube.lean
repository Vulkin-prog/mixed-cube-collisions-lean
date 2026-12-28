module

public import MixedCube.RegularFibres
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The sharp conductor exponent by a single reflection for all moduli -/

namespace Collisions.Local
open Finset Complements LocalCube Sampling.Cubes Spectrum Shifts
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate

variable {q d i : ℕ} [NeZero q] {x y z h k b c : ZMod q}
  {F : ZMod q → ℂ} {ν : ℝ} {S : Finset (ZMod q)}


/-- The eighth power is controlled by the square of the maximum Fourier
coefficient, up to three divisor factors, directly over a residue ring. -/
theorem multiplicative_cube (hv : UnitBound F) (hm : ∀ x y, F (x*y) = F x * F y)
    (hp : ∀ ξ, ‖ft F ξ‖ ≤ ν) :
    gowersNorm 3 F^8 ≤ 4*(q.divisors.card:ℝ)^3*ν^2 := by
  refine (oriented F).trans (le_trans (mul_le_mul_of_nonneg_left
    (expect_le_expect (fun d _ => fixed_orientation hv hm hp d)) (by norm_num : (0:ℝ) ≤ 2)) ?_)
  rw [← expect_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (incidence_le q)
    (by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

/-- Conductor one, even conductors and arbitrary prime powers are included. -/
theorem primitive_eighth {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    gowersNorm 3 (fun x => χ x)^8 ≤ 4*(q.divisors.card:ℝ)^3/q := by
  refine (multiplicative_cube (F := fun x => χ x) (fun x => χ.norm_le_one _)
    (fun x y => map_mul χ x y) (ft_dirichlet_norm hχ)).trans_eq ?_
  rw [div_pow,Real.sq_sqrt (by positivity),one_pow,mul_one_div]

end
end
end Collisions.Local
