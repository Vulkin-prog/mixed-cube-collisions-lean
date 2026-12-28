module

public import MixedCube.LevelMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # The fourth-root payment sums harmonically in the conductor quotient -/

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

variable {E₀ : ℕ → ℕ → Set ℝ} {w₁ : ℕ → ℕ → ℝ}

variable (hA : Admissible Y W A B D τ)
include hA


theorem Admissible.slice (hr : r ∈ Icc 1 ⌊A⌋₊) :
    ∑ d ∈ Icc 1 ⌊A/r⌋₊, reducedMass Y W τ r d^4 ≤ D^20*(r:ℝ)⁻¹ := by
  have he := (sum_sq_le_sq_sum_of_nonneg (s := Icc 1 ⌊A/r⌋₊)
    (f := fun d => rawAt Y W τ r d ^ 2) (fun _ _ => sq_nonneg _)).trans
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) (hA.energy r hr) 2)
  simp only [← pow_mul,show 2*2 = (4:ℕ) from rfl,show 10*2 = (20:ℕ) from rfl] at he
  simp only [reducedMass,div_pow,fee_four,← sum_div]
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right he (by positivity)

theorem Admissible.collected (hd : DivisorBound ⌊A⌋₊ D) (hh : harmonicMass ⌊A⌋₊ ≤ D)
    (hD : 1 ≤ D) :
    ∑ k ∈ Icc 1 ⌊A⌋₊, (collect (reducedMass Y W τ) k)^4 ≤ D^24 := by
  have h₀ := zero_lt_one.trans_le hD
  refine (sum_le_sum (fun k hk => fourth_collect (reducedMass Y W τ) hd hk)).trans ?_
  rw [← mul_sum,collect_sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun r hr => hA.slice hr)
    (by positivity : 0 ≤ D^3)).trans ?_
  rw [← mul_sum,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ D^3*D^20)).trans_eq (by ring)

theorem Admissible.point (hD : 1 ≤ D) (hr : r ∈ Icc 1 ⌊A⌋₊) (hd : d ∈ Icc 1 ⌊A/r⌋₊) :
    reducedMass Y W τ r d ≤ D^5 := by
  have h₀ := zero_lt_one.trans_le hD
  refine (div_le_self (rawAt_nn ..) (fee_one (mem_Icc.mp hr).1)).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  exact (single_le_sum (f := fun d => rawAt Y W τ r d^2) (fun _ _ => sq_nonneg _) hd).trans
    ((hA.energy r hr).trans_eq (by ring))

theorem Admissible.total (hD : 1 ≤ D) (hd : DivisorBound ⌊A⌋₊ D) (hx : B ≤ X) :
    ∑ k ∈ Icc 1 ⌊A⌋₊, collect (reducedMass Y W τ) k ≤ X*D^6 := by
  have h₀ := zero_lt_one.trans_le hD
  refine (sum_le_sum (g := fun _ => D^6) fun k hk => ?_).trans ?_
  · refine (sum_le_sum (g := fun _ => D^5) fun d hd => ?_).trans ?_
    · obtain ⟨hr,ht⟩ := factors_of_level hk hd
      exact hA.point hD hr ht
    rw [sum_const,nsmul_eq_mul,pow_succ' D 5]
    exact mul_le_mul_of_nonneg_right (hd k hk) (by positivity)
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_right ((Nat.floor_le
    (zero_le_one.trans hA.positive)).trans (hA.outer.trans hx)) (by positivity)

end
end
end Collisions.Mass
