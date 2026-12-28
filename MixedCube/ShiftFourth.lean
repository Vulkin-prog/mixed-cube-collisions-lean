module

public import MixedCube.DistinctShifts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A lower bound from distinct shifts of an arbitrary test -/

namespace Collisions.ModelBound
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter MeasureTheory Separate Shifts Mass Cube Rectangles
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

variable {γ σ u ρ : ℝ} [NeZero p] {G₁ G₂ : ZMod p → ℂ}

variable [NeZero q] [NeZero R] {χ : DirichletCharacter ℂ q}
    {v : ZMod q → ℂ} {τ₀ : ZMod R → ZMod p}

theorem restricted_fourth (F : ZMod p → ℂ) (ht : Function.Injective τ₀) (j : ZMod R) :
    (𝔼 i, ‖ft (deltaPlus F (τ₀ i-τ₀ j)) 0‖^4) ≤ p/R * gowersNorm 3 F^8 := by
  have hp := NeZero.pos p
  let v (x : ZMod p) := ∑ ξ, ‖ft (deltaPlus F x) ξ‖^4
  let f (i : ZMod R) := τ₀ i-τ₀ j
  have hf : Function.Injective f := fun _ _ he => ht (sub_left_inj.mp he)
  have he : ∑ i, v (f i) ≤ ∑ x, v x := by
    rw [← sum_image hf.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
      sum_nonneg fun _ _ => by positivity)
  have hh : ∑ x, v x = p * gowersNorm 3 F^8 := by
    rw [← derivative_fourth,Fintype.expect_eq_sum_div_card,ZMod.card,mul_div_cancel₀ _ (by positivity)]
  rw [Fintype.expect_eq_sum_div_card,ZMod.card,div_mul_eq_mul_div,← hh]
  refine div_le_div_of_nonneg_right ((sum_le_sum fun i _ => ?_).trans he) (Nat.cast_nonneg _)
  exact single_le_sum (f := fun ξ => ‖ft (deltaPlus F (f i)) ξ‖^4)
    (fun _ _ => by positivity) (mem_univ 0)

theorem shift_power (G F : ZMod p → ℂ) (hu : UnitBound G) (ht : Function.Injective τ₀)
    (hh : ∀ i, ∀ x, F x ≠ 0 → G (x + τ₀ i) = G x) :
    ‖Peaks.test G F‖^8 ≤ p/R * gowersNorm 3 F^8 := by
  rw [show (8:ℕ) = 2*4 from rfl,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (test_shift G F hu hh) 4).trans
    ((fourth_avg _).trans ?_)
  exact (expect_le_expect fun i _ => (fourth_avg _).trans
    (restricted_fourth F ht i)).trans_eq (Fintype.expect_const _)

end
end
end Collisions.ModelBound
