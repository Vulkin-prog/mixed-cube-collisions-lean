module

public import MixedCube.PairModes
public import MixedCube.GcdAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The two divisor sums in the frequency estimates -/

namespace Collisions.Pairs
open Finset PrimeVariance
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate

variable {M N R T : ℝ} {S : Finset ℤ} {g : ℤ → ℝ} {p P d D k u l : ℕ} {c : ℤ}


def active (D p : ℕ) := (range p).filter fun u => u ≠ 0 ∧ D ∣ u

theorem mem_active : u ∈ active D p ↔ u < p ∧ u ≠ 0 ∧ D ∣ u := by simp [active]

theorem gcd_active (hd : 0 < d) (hD : 0 < D) (p : ℕ) :
    ∑ u ∈ active D p, ((Nat.gcd (u/D) d):ℝ) ≤ d.divisors.card*((p:ℝ)/D) := by
  let f (u : ℕ) : ℤ := ((u/D:ℕ):ℤ)
  have he (i : ℕ) (hi : i ∈ active D p) : (i/D)*D = i :=
    Nat.div_mul_cancel (mem_active.mp hi).2.2
  refine le_trans ?_ (Graph.sum_gcd hd (by positivity : 0 ≤ (p:ℝ)/D))
  refine sum_le_sum_of_injOn f ?_ ?_ ?_ (fun _ _ _ => by positivity)
  · intro i hi j hj h
    have hh : i/D = j/D := by exact_mod_cast (show ((i/D:ℕ):ℤ) = ((j/D:ℕ):ℤ) from h)
    exact (he i hi).symm.trans ((congrArg (· * D) hh).trans (he j hj))
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have hy : 0 < i/D := Nat.pos_of_ne_zero (fun h => (mem_active.mp hi).2.1
      ((he i hi).symm.trans (by rw [h,zero_mul])))
    unfold f
    refine Graph.mem_lengths.mpr ⟨by exact_mod_cast hy,?_⟩
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (he i hi).trans_le (mem_active.mp hi).1.le
  · intro i hi; simp only [f,Int.natAbs_natCast,le_refl]

theorem gcd_range (hd : 0 < d) (hp : d ≤ P) (ht : (d.divisors.card:ℝ) ≤ T) (h : 1 ≤ T) :
    ∑ l ∈ range P, (l.gcd d:ℝ) ≤ 2*T*P := by
  have he : range P = insert 0 (active 1 P) := by
    ext x; by_cases h0 : x = 0
    · simp [h0,lt_of_lt_of_le hd hp]
    · simp [mem_active,h0]
  rw [he,sum_insert (by simp [mem_active]),Nat.gcd_zero_left]
  have hh := gcd_active hd one_pos P
  simp only [Nat.div_one,Nat.cast_one,div_one] at hh
  have h1 : (d:ℝ) ≤ P := by exact_mod_cast hp
  nlinarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg P),
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg P)]

theorem multiplicity_le (D K : ℕ) {u : ℕ} (hu : u ≠ 0) :
    multiplicity D K u ≤ u.divisors.card := by
  refine card_le_card fun k hk => Nat.mem_divisors.mpr
    ⟨(dvd_mul_left k D).trans (mem_filter.mp hk).2,hu⟩

theorem multiplicity_zero (D K : ℕ) : multiplicity D K 0 = K := by
  simp [multiplicity,Nat.card_Icc]

end
end
end Collisions.Pairs
