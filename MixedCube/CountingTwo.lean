module

public import MixedCube.Spacing
public import MixedCube.DegreePartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The second counting norm on a finite set -/

namespace Collisions
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

variable {ι κ : Type*} {S : Finset ι} {f g : ι → ℝ} {a b : ℝ}

def two (S : Finset ι) (f : ι → ℝ) := √(∑ i ∈ S, f i^2)

theorem two_nn (S : Finset ι) (f : ι → ℝ) : 0 ≤ two S f := Real.sqrt_nonneg _

theorem two_sq (S : Finset ι) (f : ι → ℝ) : (two S f)^2 = ∑ i ∈ S, f i^2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem two_bound (ha : 0 ≤ a) (hh : ∑ i ∈ S, f i^2 ≤ a^2) : two S f ≤ a :=
  le_of_sq_le_sq (by rwa [two_sq]) ha

theorem two_mono (hf : ∀ i ∈ S, 0 ≤ f i) (h : ∀ i ∈ S, f i ≤ g i) : two S f ≤ two S g := by
  apply two_bound (two_nn _ _)
  rw [two_sq]
  exact sum_le_sum fun i hi => pow_le_pow_left₀ (hf i hi) (h i hi) _

theorem two_const (ha : 0 ≤ a) (S : Finset ι) (f : ι → ℝ) :
    two S (fun i => a*f i) = a*two S f := by
  simp only [two,mul_pow,← mul_sum,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha]

theorem two_cauchy (S : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ S, f i*g i) ≤ two S f*two S g := by
  apply le_of_sq_le_sq _ (mul_nonneg (two_nn ..) (two_nn ..))
  rw [mul_pow,two_sq,two_sq]
  exact sum_mul_sq_le_sq_mul_sq S f g

theorem two_add (S : Finset ι) (f g : ι → ℝ) :
    two S (fun i => f i+g i) ≤ two S f+two S g := by
  refine two_bound (add_nonneg (two_nn ..) (two_nn ..)) ?_
  simp only [add_sq,sum_add_distrib,mul_assoc,← mul_sum,two_sq]
  linarith [two_cauchy S f g]

theorem two_sum (S : Finset ι) (T : Finset κ) (F : κ → ι → ℝ) :
    two S (fun i => ∑ j ∈ T, F j i) ≤ ∑ j ∈ T, two S (F j) := by
  induction T using Finset.induction_on with
  | empty => simp [two]
  | @insert j T hj ih =>
    simp only [sum_insert hj]
    exact (two_add ..).trans (add_le_add le_rfl ih)

end
end
end Collisions
