module

public import MixedCube.ModelUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Detecting a test invariant under a set of translates -/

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

theorem delta_for_zero (F : ZMod p → ℂ) (i j : ZMod p) :
    (𝔼 x, F (x-i)*star (F (x-j))) = ft (deltaPlus F (j-i)) 0 := by
  simp only [ft,wave_zero,star_one,mul_one]
  refine Fintype.expect_equiv (Equiv.subRight j) _ _ fun x => ?_
  rw [Equiv.subRight_apply,deltaPlus,show x-j+(j-i)=x-i by ring]

theorem test_shift (G F : ZMod p → ℂ)
    (hu : UnitBound G) (hh : ∀ i, ∀ x, F x ≠ 0 → G (x + τ₀ i) = G x) :
    ‖Peaks.test G F‖^2 ≤ 𝔼 i, 𝔼 j, ‖ft (deltaPlus F (τ₀ j-τ₀ i)) 0‖ := by
  have he (i : ZMod R) : (𝔼 x, F (x-τ₀ i)*G x) = Peaks.test G F := by
    refine Fintype.expect_equiv (Equiv.subRight (τ₀ i)) _ _ fun x => ?_
    rw [Equiv.subRight_apply]
    by_cases hz : F (x-τ₀ i) = 0
    · rw [hz,zero_mul,zero_mul]
    rw [← hh i _ hz,sub_add_cancel]
  have ht : Peaks.test G F = 𝔼 x, (𝔼 i, F (x-τ₀ i))*G x := by
    simp_rw [expect_mul]
    rw [expect_comm]
    simp_rw [he,Fintype.expect_const]
  rw [ht]
  refine (Shifts.remove _ G hu).trans ?_
  rw [mean_square_family_eq_cross_re (fun i x => F (x-τ₀ i))]
  simp_rw [delta_for_zero,expect_re]
  exact expect_le_expect fun i _ => expect_le_expect fun j _ => Complex.re_le_norm _

theorem fourth_avg {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    (𝔼 x, f x)^4 ≤ 𝔼 x, f x^4 := by
  have he := expect_square_le f
  simp only [show (4:ℕ) = 2*2 from rfl,pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) he 2).trans (expect_square_le _)

end
end
end Collisions.ModelBound
