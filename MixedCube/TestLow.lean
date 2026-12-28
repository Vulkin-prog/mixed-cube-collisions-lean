module

public import MixedCube.LowKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Uniform estimates for linear tests of a conductor cutoff -/

namespace Collisions.Marked
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto ray ch l2)
open FreeNumerator.Conduct (pool mem_pool zeta chiDelta lifted)
open DirichletCharacter
open Complements.Central (tau Point Cover same target target_coe target_unit inside in_box below_power)
open Collisions.Progressions (Ambient Between Near Inner Small)
variable {ι κ μ : Type*} {p q c d j k l r i w z f m n h g b u v t e L₀ D₀ q₁ q₂ r₁ r₂ n₁ n₂ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ ν ω σ x y ζ t₁ t₂ : ℝ} {a s s' : ℤ}
    {F G : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {E : Finset ι} {f₁ f₂ : ι → ℂ}


open Collisions.Progressions (rawTest Test test test_apply onSet onSet_apply span count_class)
open Collisions.Progressions (weighted weighted_apply)
open Complements.Central (divisor_totient tau_one)
variable {P P' : Test}

variable [NeZero q]

theorem low_expansion (hc : c.Coprime q) (W : ℝ) :
    low W q c = (q.totient:ℂ)⁻¹ •
      ∑ f ∈ q.divisors.filter (fun f : ℕ => (f:ℝ) ≤ W),
        ∑ i ∈ f.divisors, (Bilinear.mu i * ((f/i).totient:ℂ)) • cut q (f/i) c := by
  ext n
  simp only [low_eq hc,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]

theorem low_test (hc : c.Coprime q) (hB : 0 ≤ B)
    (ht : ∀ d ∈ q.divisors, (d:ℝ) ≤ W → (d:ℝ) * ‖P (cut q d c)‖ ≤ B) :
    ‖P (low W q c)‖ ≤ tau q^3 * B / q := by
  have hp := NeZero.pos q
  have hf := Nat.totient_pos.mpr hp
  have ha := divisor_totient (Nat.mem_divisors.mpr (And.intro (dvd_refl q) hp.ne'))
  have hb : 0 < tau q := lt_of_lt_of_le zero_lt_one (tau_one _)
  rw [low_expansion hc, map_smul,smul_eq_mul,norm_mul,norm_inv,Complex.norm_natCast]
  simp only [map_sum,map_smul,smul_eq_mul]
  let I := q.divisors.filter (fun f : ℕ => (f:ℝ) ≤ W)
  have he (f : ℕ) (h : f ∈ I) :
      ‖∑ i ∈ f.divisors, Bilinear.mu i * ((f/i).totient:ℂ) * P (cut q (f/i) c)‖ ≤ tau q * B := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    have hs : f.divisors ⊆ q.divisors := by
      intro i hi
      exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hi)
        (Nat.dvd_of_mem_divisors h₁),hp.ne'⟩
    refine (norm_sum_le ..).trans ((sum_le_sum (g:=fun _ => B) fun i hi => ?_).trans ?_)
    · rw [norm_mul,norm_mul,Complex.norm_natCast]
      have hd := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hi)
      have hd' := hs (Nat.mem_divisors.mpr ⟨hd,(Nat.pos_of_mem_divisors h₁).ne'⟩)
      refine le_trans ?_ (ht _ hd' ((Nat.cast_le.mpr (Nat.div_le_self _ _)).trans h₂))
      gcongr
      exact (mul_le_of_le_one_left (by positivity) (Bilinear.mu_le i)).trans
        (Nat.cast_le.mpr (Nat.totient_le _))
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) hB
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ he) (by positivity)) ?_
  rw [sum_const,nsmul_eq_mul]
  have hi : (I.card:ℝ) ≤ tau q := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  calc
    _ ≤ (q.totient:ℝ)⁻¹ * (tau q * (tau q * B)) := by gcongr
    _ ≤ _ := by
      rw [inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ tau q^2 * B by positivity)]

end
end
end Collisions.Marked
