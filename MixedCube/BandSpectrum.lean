module

public import MixedCube.PositiveBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The nonnegative cosine expansion and its uniform coefficient bound -/

namespace Collisions.Pairs
open Finset PrimeVariance
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate


variable {p n : ℕ}

def ties (n i u : ℕ) := (range n).filter (fun j => (i-j)+(j-i) = u)

def coeff (p u : ℕ) :=
  ∑ n ∈ Icc 1 p, (∑ i ∈ range n, ((ties n i u).card:ℝ)) / (n:ℝ)^2

theorem ties_le (n i u : ℕ) : (ties n i u).card ≤ 2 := by
  have h : ties n i u ⊆ {i-u,i+u} := by
    intro j hj
    have := (mem_filter.mp hj).2
    simp only [mem_insert,mem_singleton]; omega
  exact (card_le_card h).trans ((card_insert_le ..).trans (by simp))

theorem coeff_nonneg (p u : ℕ) : 0 ≤ coeff p u := by unfold coeff; positivity

theorem coeff_le (p u : ℕ) : coeff p u ≤ 2*(1+Real.log p) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log p) (by norm_num))
  rw [harmonic_eq_sum_Icc,Rat.cast_sum,mul_sum]
  refine sum_le_sum fun n hn => ?_
  have h : (0:ℝ) < n := by exact_mod_cast (show 0 < n from (mem_Icc.mp hn).1)
  rw [Rat.cast_inv,Rat.cast_natCast,div_le_iff₀ (by positivity)]
  have he : 2*(n:ℝ)⁻¹*(n:ℝ)^2 = ∑ _i ∈ range n, (2:ℝ) := by simp; field_simp
  rw [he]
  exact sum_le_sum fun i _ => by exact_mod_cast ties_le n i u

theorem phase_dist (i j : ℕ) (x : ℝ) :
    (phase (i*x-j*x)).re = (phase ((((i-j)+(j-i):ℕ):ℝ)*x)).re := by
  rcases le_total i j with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,sub_mul,← neg_sub,phase_neg,Complex.conj_re]
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,sub_mul]

theorem peak_eq (x : ℝ) (hn : n ≤ p) :
    peak n x = ∑ u ∈ range p,
      ((∑ i ∈ range n, ((ties n i u).card:ℝ)) / (n:ℝ)^2) * (phase (u*x)).re := by
  simp only [peak,wave_expand,sum_div,sum_mul]
  rw [sum_comm (s := range p)]
  refine sum_congr rfl fun i hi => ?_
  have h : ∀ j ∈ range n, (i-j)+(j-i) ∈ range p := by
    intro j hj; rw [mem_range] at *; omega
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun u _ => ?_
  calc
    _ = ∑ _ ∈ ties n i u, (phase (u*x)).re / (n:ℝ)^2 := by
      exact sum_congr rfl fun j hj => by rw [phase_dist,(mem_filter.mp hj).2]
    _ = _ := by simp; ring

theorem band_eq (p : ℕ) (x : ℝ) :
    band p x = ∑ u ∈ range p, coeff p u * (phase (u*x)).re := by
  unfold coeff band
  simp only [sum_mul]
  rw [sum_comm (s := range p)]
  exact sum_congr rfl fun _ hn => peak_eq x (mem_Icc.mp hn).2

theorem band_period (p : ℕ) (x : ℝ) (w : ℤ) : band p (x+w) = band p x := by
  rw [band_eq,band_eq]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_add,phase_add,(phase_eq_one (x := (i:ℝ)*w)).mpr ⟨(i:ℤ)*w,by push_cast; rfl⟩,mul_one]

end
end
end Collisions.Pairs
