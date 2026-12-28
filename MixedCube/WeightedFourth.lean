module

public import MixedCube.RowFourth
public import KloostermanComplements.HarmonicGcd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Weighted convexity and the arithmetic sum on one positive input -/

namespace Collisions.Mass
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter MeasureTheory Separate Peaks Shifts
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance PrimeVariance.LargeSieve PrimeVariance.Height

variable {p R q d l r i j g k w z : ℕ} {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ} {s : Band} {f : Frequency}
    {Y : Series ι} {t u v y : ℝ} {J : ℕ} {P : Finset Frequency}

variable {τ Λ : ℕ → ℝ}


theorem weighted_sq {s : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (f : ι → ℝ) :
    (∑ i ∈ s, w i * f i)^2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * f i^2 := by
  have he := sum_mul_sq_le_sq_mul_sq s (fun i => √(w i)) (fun i => √(w i)*f i)
  simp only [← mul_assoc,← sq,mul_pow] at he
  have hh : ∑ i ∈ s, (√(w i))^2 = ∑ i ∈ s, w i :=
    sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)
  have ht (g : ι → ℝ) : ∑ i ∈ s, (√(w i))^2*g i = ∑ i ∈ s, w i*g i :=
    sum_congr rfl fun i hi => by rw [Real.sq_sqrt (hw i hi)]
  rwa [hh,ht,ht] at he

theorem weighted_fourth {s : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hu : ∑ i ∈ s, w i ≤ A) (f : ι → ℝ) :
    (∑ i ∈ s, w i*f i)^4 ≤ A^3 * ∑ i ∈ s, w i * f i^4 := by
  have ha := sum_nonneg hw
  have he := weighted_sq hw (fun i => f i^2)
  simp only [← pow_mul,show 2*2 = (4:ℕ) by decide] at he
  have hh := pow_le_pow_left₀ (sq_nonneg _) (weighted_sq hw f) 2
  rw [← pow_mul,mul_pow] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_)
  rw [← mul_assoc,← pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hu _)
    (sum_nonneg fun i hi => mul_nonneg (hw i hi) (by positivity))

theorem common_weight (R z : ℕ) (hz : 0 < z) :
    (∑ r ∈ Icc 1 R, ∑ l ∈ r.divisors, if l ∣ z then (l:ℝ)/r else 0) ≤
    z.divisors.card * harmonicMass R := by
  have he (r : ℕ) (hr : r ∈ Icc 1 R) :
      ∑ l ∈ r.divisors, (if l ∣ z then (l:ℝ)/r else 0) =
      ∑ l ∈ z.divisors, (l:ℝ) * Peaks.unitMass l r := by
    simp only [Peaks.unitMass,mul_ite,mul_zero,← div_eq_mul_inv]
    rw [← sum_filter,← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext d
    simp [Nat.mem_divisors,hz.ne',(show r ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hr).1),and_comm]
  rw [sum_congr rfl he,sum_comm]
  refine (sum_le_sum (g := fun _ => harmonicMass R) fun l hl => ?_).trans_eq (by simp)
  have hp := Nat.pos_of_mem_divisors hl
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (multiple_total hp R)
    (Nat.cast_nonneg _)).trans_eq (by field_simp)

end
end
end Collisions.Mass
