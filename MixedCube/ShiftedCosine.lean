module

public import MixedCube.PhaseTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Orthogonality of translates on an arithmetic sublattice -/

namespace Collisions.Pairs
open Finset PrimeVariance
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate


variable {ι : Type*} {P q : ℕ}

def transfer (W : Finset ι) (F : ι → ℝ) (H : ι → ℤ) (P q : ℕ) (B : ℝ → ℝ) :=
  ∑ i ∈ W, ∑ j ∈ W, ∑ y ∈ range q,
    if (P:ℤ) ∣ H i-H j then B (F i-F j-(y:ℝ)/q) else 0

def amps (W : Finset ι) (F : ι → ℝ) (H : ι → ℤ) (P u : ℕ) :=
  ∑ l ∈ range P, wave W fun i => u*F i + (l:ℝ)*H i/P

theorem amps_formula (hp : 0 < P) (W : Finset ι) (F : ι → ℝ) (H : ι → ℤ) (u : ℕ) :
    amps W F H P u = (P:ℝ)*∑ i ∈ W, ∑ j ∈ W,
      if (P:ℤ) ∣ H i-H j then (phase (u*(F i-F j))).re else 0 := by
  simp only [amps,wave_expand]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h := congrArg Complex.re (restrict_phase hp (H i-H j) (u*(F i-F j)))
  have he (l : ℕ) :
      u*F i+(l:ℝ)*H i/P-(u*F j+(l:ℝ)*H j/P) =
        u*(F i-F j)+(l:ℝ)*((H i-H j:ℤ):ℝ)/P := by push_cast; ring
  simpa only [he,Complex.re_sum,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero,apply_ite Complex.re,Complex.zero_re] using h.symm

theorem transfer_cosine (hp : 0 < P) (hq : 0 < q)
    (W : Finset ι) (F : ι → ℝ) (H : ι → ℤ) (u : ℕ) :
    (P:ℝ)*transfer W F H P q (fun x => (phase (u*x)).re) =
      if q ∣ u then (q:ℝ)*amps W F H P u else 0 := by
  have he (x : ℝ) : ∑ y ∈ range q, (phase (u*(x-(y:ℝ)/q))).re =
      if q ∣ u then (q:ℝ)*(phase (u*x)).re else 0 := by
    rw [← Complex.re_sum,sum_shifts hq]
    simp only [apply_ite Complex.re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
      zero_mul,sub_zero,Complex.zero_re]
  simp only [transfer,← ite_sum_zero,he,amps_formula hp]
  by_cases h : q ∣ u
  · rw [ite_eq_left h,mul_left_comm]
    simp only [h,↓reduceIte,mul_sum,mul_ite,mul_zero]
  · simp [h]

end
end
end Collisions.Pairs
