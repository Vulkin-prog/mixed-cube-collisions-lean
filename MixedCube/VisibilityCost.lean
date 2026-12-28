module

public import MixedCube.PolynomialRegion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Retaining the densities in the Möbius expansion -/

namespace Collisions.Zero
open Finset Real Filter Complements Plane Columns Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}


variable {s : Finset Point} {F : Point → ℂ} {U₀ : ℕ → ℝ}

theorem reciprocal_split (hj : 0 < j) (f : ℕ → ℝ) (hp : ∀ i, 0 ≤ U₀ i)
    (hu : ∀ i ∈ Icc 1 j, f i ≤ U₀ i) (hv : ∀ i ∈ Icc 1 ⌊R⌋₊, f i ≤ 9 * (R/i)^2) :
    ∑ i ∈ Icc 1 ⌊R⌋₊, f i ≤ ∑ i ∈ Icc 1 j, U₀ i + 18*R^2/j := by
  rw [← sum_filter_add_sum_filter_not (Icc 1 ⌊R⌋₊) (fun i => i ≤ j)]
  apply add_le_add
  · have hs : ((Icc 1 ⌊R⌋₊).filter fun i => i ≤ j) ⊆ Icc 1 j :=
      fun _ hi => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
    exact (sum_le_sum (fun i hi => hu i (hs hi))).trans
      (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hp i))
  have he : ((Icc 1 ⌊R⌋₊).filter fun i => ¬ i ≤ j) = Ico (j+1) (⌊R⌋₊+1) := by
    ext x; simp only [mem_filter,mem_Icc,mem_Ico];omega
  have ht := reciprocal_tail (by positivity : 0 < (j:ℝ)) ⌊R⌋₊
  rw [Nat.floor_natCast,← he] at ht
  refine (sum_le_sum fun i hi => hv i (mem_filter.mp hi).1).trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 9*R^2)).trans_eq (by ring))
  rw [mul_sum]
  exact sum_le_sum fun _ _ => le_of_eq (by ring)

theorem visible_bound (hs : s ⊆ square R) (hr : 0 ≤ R) (hz : ∀ x ∈ s, x ≠ 0)
    (hf : ∀ x, ‖F x‖ ≤ 1) (hj : 0 < j) (hp : ∀ i, 0 ≤ U₀ i)
    (hu : ∀ i ∈ Icc 1 j, ‖∑ x ∈ divisible s i, F x‖ ≤ U₀ i) :
    ‖∑ x ∈ visible s, F x‖ ≤ ∑ i ∈ Icc 1 j, U₀ i + 18*R^2/j := by
  rw [remove_primitive hs hz]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ =>
    (norm_mul _ _).le.trans (mul_le_of_le_one_left (norm_nonneg _)
      (FreeNumerator.mu_bound i))).trans ?_)
  refine reciprocal_split hj _ hp hu ?_
  intro i hi
  obtain ⟨hl,hu'⟩ := mem_Icc.mp hi
  refine (norm_sum_le _ _).trans ((sum_le_sum fun x _ => hf x).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact divisible_card hs hl ((Nat.cast_le.mpr hu').trans (Nat.floor_le hr))

end
end
end Collisions.Zero
