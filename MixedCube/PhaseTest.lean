module

public import MixedCube.BandSpectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Finite group tests written in real lifts -/

namespace Collisions.Pairs
open Finset PrimeVariance
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate


variable {p q : ℕ}

theorem int_iff (hp : 0 < p) (z : ℤ) :
    (∃ n : ℤ, (z:ℝ)/p = n) ↔ (p:ℤ) ∣ z := by
  have hh : (0:ℝ) < p := by exact_mod_cast hp
  constructor
  · rintro ⟨n,hn⟩
    rw [div_eq_iff hh.ne',mul_comm] at hn
    exact ⟨n,by exact_mod_cast hn⟩
  · rintro ⟨n,rfl⟩
    refine ⟨n,?_⟩
    push_cast; field_simp

theorem phase_test (hp : 0 < p) (z : ℤ) :
    ∑ i ∈ range p, phase ((i:ℝ)*z/p) = if (p:ℤ) ∣ z then (p:ℂ) else 0 := by
  have he : ∃ n : ℤ, (p:ℝ)*((z:ℝ)/p) = n := ⟨z,by field_simp⟩
  simp_rw [mul_div_assoc,phase_sum he,phase_eq_one,int_iff hp]

theorem sum_shifts (hq : 0 < q) (u : ℕ) (x : ℝ) :
    ∑ y ∈ range q, phase (u*(x-(y:ℝ)/q)) =
      if q ∣ u then (q:ℂ)*phase (u*x) else 0 := by
  have he (y : ℕ) : (u:ℝ)*(x-(y:ℝ)/q) = (y:ℝ)*(-(u:ℤ):ℤ)/q + u*x := by push_cast; ring
  simp_rw [he,phase_add,← sum_mul,phase_test hq,dvd_neg,Int.natCast_dvd_natCast,ite_mul,zero_mul]

theorem restrict_phase (hp : 0 < p) (z : ℤ) (x : ℝ) :
    (p:ℂ)*(if (p:ℤ) ∣ z then phase x else 0) =
      ∑ l ∈ range p, phase (x+(l:ℝ)*z/p) := by
  simp_rw [phase_add,← mul_sum,phase_test hp]
  split <;> simp [mul_comm]

end
end
end Collisions.Pairs
