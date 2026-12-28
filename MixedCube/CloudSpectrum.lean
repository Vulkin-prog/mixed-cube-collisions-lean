module

public import MixedCube.ShiftedCosine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A single positive extension over all denominators and all translates -/

namespace Collisions.Pairs
open Finset PrimeVariance
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate


variable {ι : Type*} {P D q k : ℕ}

theorem band_transfer (W : Finset ι) (F : ι → ℝ) (H : ι → ℤ) (p P q : ℕ) :
    transfer W F H P q (band p) =
      ∑ u ∈ range p, coeff p u * transfer W F H P q (fun x => (phase (u*x)).re) := by
  simp only [transfer,band_eq,mul_sum]
  rw [sum_comm (s := range p)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := range p)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm (s := range p)]
  exact sum_congr rfl fun y _ => by simp only [ite_sum_zero,mul_ite,mul_zero]

def cloud (W : Finset ι) (F : ι → ℝ) (H : ι → ℤ) (p P D K : ℕ) :=
  ∑ k ∈ Icc 1 K, transfer W F H P (D*k) (band p) / k

def multiplicity (D K u : ℕ) := ((Icc 1 K).filter (fun k => D*k ∣ u)).card

theorem single_frequency (hp : 0 < P) (hd : 0 < D) (hk : 0 < k)
    (W : Finset ι) (F : ι → ℝ) (H : ι → ℤ) (p u : ℕ) :
    (P:ℝ)*(coeff p u*transfer W F H P (D*k) (fun x => (phase (u*x)).re)/k) =
      if D*k ∣ u then (D:ℝ)*coeff p u*amps W F H P u else 0 := by
  rw [← mul_div_assoc, mul_left_comm,transfer_cosine hp (mul_pos hd hk)]
  split <;> push_cast <;> field_simp; ring

theorem cloud_eq (hp : 0 < P) (hd : 0 < D)
    (W : Finset ι) (F : ι → ℝ) (H : ι → ℤ) (p K : ℕ) :
    (P:ℝ)*cloud W F H p P D K =
      ∑ u ∈ range p, (D:ℝ)*coeff p u*multiplicity D K u*amps W F H P u := by
  simp only [cloud,band_transfer,sum_div,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have h (k : ℕ) (hk : k ∈ Icc 1 K) := single_frequency hp hd (mem_Icc.mp hk).1 W F H p u
  rw [sum_congr rfl h,← sum_filter,sum_const,nsmul_eq_mul]
  unfold multiplicity; ring

end
end
end Collisions.Pairs
