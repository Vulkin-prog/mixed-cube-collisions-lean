module

/- SPDX-License-Identifier: Apache-2.0
   Adapted for two independent heights by OpenAI Codex.
   Source: Goldbach Proofs contributors, CGandGameEngineLearner/goldbach-proofs at
   9477d40ea322195b6f33fc5c2c8621e7e97704b9, via KloostermanComplements,
   Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIAux00. -/

public import MixedCube.LevSigned

/-! # A fourth absolute moment for the Fourier density of the positive test -/

namespace Collisions.Levels
open MeasureTheory Set Filter Erdos287 MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform ClassicalDI ClassicalDI.CorrectedBound DIBilinear DIAverage IntervalMean DoubleHeight
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate Topology

variable {N u v : ℕ} {Y Z W P Q A E : ℝ} {a b : ℤ → ℂ}
  {I J : Finset ℤ} {S T : Finset ℕ} {α β : ℕ → ℂ}

open SpectralProbe.ExchangeBudget
variable {hN : 0 < N} {hv : 0 < v} {hu : 0 < u} {hY : 1 ≤ Y} {g : LogTest Y}

variable {C D H L U V X R t s : ℝ} {c q d j m n : ℕ} {a₁ a₂ k₁ k₂ : ℤ}

open ClassicalDI.Tests
def moment : ℝ := ∫ t : ℝ, (1+|t|)^4 * ‖densityFourierDensity t‖

theorem moment_nn : 0 ≤ moment :=
  integral_nonneg fun _ => by positivity

theorem fourth_integrable :
    Integrable (fun t : ℝ => (1+|t|)^4 * ‖densityFourierDensity t‖) := by
  have hm : Continuous (fun t : ℝ => (1+|t|)^4 * ‖densityFourierDensity t‖) :=
    ((continuous_const.add continuous_abs).pow 4).mul densityFourierDensity_continuous.norm
  apply (integrable_inv_one_add_sq.const_mul ((2:ℝ)^5*densityFourierBudget 6)).mono'
    hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (le_mul_inv_iff₀ (by positivity : 0 < 1+t^2)).mpr
  have hsq : 1+t^2 ≤ (1+|t|)^2 := by nlinarith [abs_nonneg t,sq_abs t]
  have hpow : (1+|t|)^6 ≤ (2:ℝ)^5*(1+|t|^6) := by
    simpa only [one_pow] using add_pow_le zero_le_one (abs_nonneg t) 6
  calc
    _ ≤ (1+|t|)^4 * ‖densityFourierDensity t‖ * (1+|t|)^2 := by gcongr
    _ = (1+|t|)^6 * ‖densityFourierDensity t‖ := by ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans ?_
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (densityFourierDensity_weighted_bound 6 t)
        (by positivity)

end
end
end Collisions.Levels
