module

public import MixedCube.KernelAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # An L-infinity bound for every set of conductors -/

namespace Collisions.Projection
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto denom den_pos den_dvd ray ch recPhase l2 Ksum
  freeMax highSet)
open FreeNumerator.Conduct (pool mem_pool project coef mem_pos complete chiDelta zeta)
open DirichletCharacter

variable {ι κ : Type*} {p q c d j k l r i w z f m n h D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ : ℝ} {a b e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {F₀ G₀ : ZMod p → ℂ} {s : Finset ι} {v₁ v₂ : ι → ℂ}

variable [NeZero q] {z₀ : DC q → ℂ}

theorem exact_kernel (hd : d ∈ q.divisors) (χ : DC q) :
    (if χ.conductor = d then (1:ℂ) else 0) =
      ∑ i ∈ d.divisors, if χ.conductor ∣ d/i then Bilinear.mu i else 0 := by
  have hp := Nat.pos_of_mem_divisors hd
  have hn : (d:ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have he := Bilinear.exact_divisor hn hp (by simp) (Nat.pos_of_ne_zero χ.conductor_ne_zero)
  simp only [eq_comm (a := d) (b := χ.conductor)] at he
  simp only [Bilinear.ds,Int.natAbs_natCast] at he
  refine he.trans (sum_congr rfl fun i hi => ?_)
  simp only [Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mem_divisors hi),mul_comm i]

theorem Bounded.level (hz : Bounded z₀ A) (hd : d ∈ q.divisors) :
    ‖∑ χ : DC q with χ.conductor = d, z₀ χ‖ ≤ (q.divisors.card:ℝ)*A := by
  have hq := Nat.dvd_of_mem_divisors hd
  have he : (∑ χ : DC q with χ.conductor = d, z₀ χ) =
      ∑ i ∈ d.divisors, Bilinear.mu i * ∑ χ : DC q with χ.conductor ∣ d/i, z₀ χ := by
    simp only [sum_filter,mul_sum]
    rw [sum_comm (s := d.divisors)]
    refine sum_congr rfl fun χ _ => ?_
    have hi := congrArg (fun y : ℂ => y*z₀ χ) (exact_kernel hd χ)
    simpa only [sum_mul,ite_mul,zero_mul,one_mul,mul_ite,mul_zero] using hi
  rw [he]
  have hp := (norm_nonneg _).trans (hz 1)
  have hc : d.divisors ⊆ q.divisors := by
    intro i hi
    exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hi) hq,NeZero.ne _⟩
  refine (norm_sum_le_of_le d.divisors (fun i hi => ?_ : ∀ i ∈ d.divisors,
    ‖Bilinear.mu i * ∑ χ : DC q with χ.conductor ∣ d/i, z₀ χ‖ ≤ A)).trans ?_
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Bilinear.mu_le _)).trans
      (hz.dvd (dvd_trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hi)) hq))
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hc)) hp

theorem Bounded.pool_bound (hz : Bounded z₀ A) (I : Finset ℕ) :
    ‖∑ χ ∈ pool I q, z₀ χ‖ ≤ (q.divisors.card:ℝ)^2*A := by
  have hp := (norm_nonneg _).trans (hz 1)
  have hh (χ : DC q) (_ : χ ∈ univ) : χ.conductor ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne _⟩
  rw [pool,sum_filter,← sum_fiberwise_of_maps_to hh]
  have he (d : ℕ) (hd : d ∈ q.divisors) :
      ‖∑ χ : DC q with χ.conductor = d, if χ.conductor ∈ I then z₀ χ else 0‖ ≤
        (q.divisors.card:ℝ)*A := by
    by_cases h : d ∈ I
    · refine le_trans (le_of_eq (congrArg norm ?_)) (hz.level hd)
      exact sum_congr rfl fun χ hχ => ite_eq_left ((mem_filter.mp hχ).2.symm ▸ h)
    rw [sum_eq_zero (fun χ hχ => ite_eq_right (by rw [(mem_filter.mp hχ).2];exact h)),norm_zero]
    positivity
  exact (norm_sum_le_of_le _ he).trans_eq (by rw [sum_const,nsmul_eq_mul,sq,mul_assoc])

end
end
end Collisions.Projection
