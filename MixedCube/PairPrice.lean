module

public import MixedCube.ModeSurvey
public import KloostermanComplements.HarmonicGcd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Two harmonic sums control both the common divisor and the new frequency -/

namespace Collisions.Zero
open Finset Real Filter Complements Plane Columns Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}


open Peaks

theorem dens_total (hd : 0 < d) (n : ℕ) :
    ∑ i ∈ Icc 1 n, dens i d ≤ d.divisors.card * harmonicMass n := by
  have hh (i : ℕ) : dens i d ≤ ∑ j ∈ d.divisors, (j:ℝ)*unitMass j i := by
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun j : ℕ => (j:ℝ)*unitMass j i)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (unitMass_nn _ _))
      (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right i d,hd.ne'⟩))
    rw [dens,div_eq_mul_inv,unitMass,ite_eq_left (Nat.gcd_dvd_left i d)]
  refine (sum_le_sum (fun i _ => hh i)).trans ?_
  rw [sum_comm]
  refine le_trans (sum_le_sum (g := fun _ => harmonicMass n) ?_) (by simp)
  intro j hj
  have hp := Nat.pos_of_mem_divisors hj
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (multiple_total hp n) (Nat.cast_nonneg _)).trans_eq
    (by field_simp)

theorem pair_majorant (i m d q : ℕ) :
    pairCost i m d q ≤ 4 * √(d:ℝ) * (dens i m + dens i q) := by
  have hm := dens_nn i m
  have hq := dens_nn i q
  apply le_of_sq_le_sq _ (by positivity)
  rw [pairCost,spread,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  have he : 45 * dens i m * dens i q ≤ 16*(dens i m + dens i q)^2 := by
    nlinarith [sq_nonneg (dens i m - dens i q),mul_nonneg hm hq]
  nlinarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) d)]

theorem pair_total {q : ℕ} (hm : 0 < m) (hq : 0 < q)
    (ht : (m.divisors.card:ℝ) ≤ U) (hv : (q.divisors.card:ℝ) ≤ U) (n d : ℕ) :
    ∑ i ∈ Icc 1 n, pairCost i m d q ≤ 8*√(d:ℝ)*U*harmonicMass n := by
  refine (sum_le_sum (fun i _ => pair_majorant i m d q)).trans ?_
  rw [← mul_sum,sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add
    ((dens_total hm n).trans (mul_le_mul_of_nonneg_right ht (harmonic_nn _)))
    ((dens_total hq n).trans (mul_le_mul_of_nonneg_right hv (harmonic_nn _))))
    (by positivity : 0 ≤ 4*√(d:ℝ))).trans_eq (by ring)

end
end
end Collisions.Zero
