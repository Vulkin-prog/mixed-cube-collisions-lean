module

public import MixedCube.PairRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Averaging a low projection over the short factor -/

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
open FreeNumerator (mem_box card_box)

def aim (z : ℂ) := (‖z‖:ℂ)/z

theorem aim_bound (z : ℂ) : ‖aim z‖ ≤ 1 := by
  rw [aim,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  exact div_le_one_of_le₀ le_rfl (norm_nonneg _)

theorem aim_mul (z : ℂ) : aim z * z = (‖z‖:ℂ) := by
  by_cases h : z = 0
  · simp [h]
  exact div_mul_cancel₀ _ h

theorem aim_sum (E : Finset ι) (G : ι → ℂ) :
    ‖∑ i ∈ E, aim (G i) * G i‖ = ∑ i ∈ E, ‖G i‖ := by
  simp only [aim_mul,← Complex.ofReal_sum,Complex.norm_real]
  exact Real.norm_of_nonneg (by positivity)

theorem box_span (hn : 0 ≤ N) : span (box N) N := by
  intro i hi j hj
  linarith [(mem_box hn).mp hi,(mem_box hn).mp hj]

theorem Line.box (hf : Line d F) (hp : 0 < d) (hn : 0 ≤ N) :
    ∑ i ∈ FreeNumerator.box N, ‖F i‖ ≤ 1 + N/d := by
  by_cases ht : ∀ i, F i = 0
  · simp only [ht,norm_zero,sum_const_zero]
    positivity
  push Not at ht
  obtain ⟨c,hc⟩ := ht
  rw [hf c hc]
  simp only [rawTest,apply_ite norm,norm_one,norm_zero,← sum_filter,sum_const,nsmul_eq_mul,
    mul_one]
  exact count_class hp hn (box_span hn) _

theorem low_mass [NeZero q] (hc : c.Coprime q) (hw : W ≤ N) (hn : 0 ≤ N) (m : ℕ) :
    ∑ i ∈ box N, ‖low W q c (m*i)‖ ≤ tau q^3 * (2*N) / q := by
  rw [← aim_sum (box N) (fun i => low W q c (m*i))]
  let P := test (box N) (fun i => m*i) (fun i => aim (low W q c (m*i)))
  change ‖P (low W q c)‖ ≤ _
  refine low_test hc (by positivity) ?_
  intro d hd hd'
  have hp := Nat.pos_of_mem_divisors hd
  refine le_trans (b := d * (1 + N/d)) ?_ ?_
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold P
    rw [test_apply]
    refine le_trans (norm_sum_le ..) ((sum_le_sum ?_).trans
      ((Line.times (hc.of_dvd_right (Nat.dvd_of_mem_divisors hd)) m).box hp hn))
    intro i _
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (aim_bound _)).trans ?_
    unfold cut
    split
    · exact le_rfl
    rw [norm_zero]
    exact norm_nonneg _
  rw [mul_add,mul_one,mul_div_cancel₀ _ (by positivity)]
  linarith

end
end
end Collisions.Marked
