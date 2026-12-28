module

public import MixedCube.LevelBudget

/-! # A bound for the spectral integral up to any truncation height -/

namespace Collisions.Levels
open MeasureTheory Set Filter Erdos287 MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform ClassicalDI ClassicalDI.CorrectedBound DIBilinear DIAverage IntervalMean
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate Topology

variable {N u v : ℕ} {Y Z W P Q A E : ℝ} {a b : ℤ → ℂ}
  {I J : Finset ℤ} {S T : Finset ℕ} {α β : ℕ → ℂ}

open SpectralProbe.ExchangeBudget
variable {hN : 0 < N} {hv : 0 < v} {hu : 0 < u} {hY : 1 ≤ Y} {g : LogTest Y}


def bill (g : LogTest Y) (Z W A E : ℝ) :=
  (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) * penalty Y Z W) *
      Real.sqrt A * Real.sqrt E

theorem band_bound (w : CuspNormalizer.Data u v)
    (hi : Ticket (Nat.mul_pos hu hv) P Z I a A)
    (hj : Ticket (Nat.mul_pos hu hv) Q W J (fun n => conj (b n)) E)
    {t : ℝ} (ht : 1/4 ≤ t) (same : Bool) :
    ‖mixedBandPairing w hu hv t g hY I J a b hi.nz hj.nz same‖ ≤ bill g Z W A E := by
  have hh := two_column_bound w hu hv t ht I J a b hi.scale hj.scale hi.height hj.height g hY
    hi.nz hj.nz hi.supports hj.supports
    (bandCoefficientVector_scalar_support ..) (bandCoefficientVector_scalar_support ..) same
  have hb : Real.exp 301000 * (1 + Q / (u * v : ℕ)) *
      (∑ n ∈ J, ‖b n‖ ^ 2) +
      surfaceMass (Nat.mul_pos hu hv) W J (fun n => conj (b n)) hj.nz ≤ E := by
    simpa only [energy,coefficientMass,Complex.norm_conj] using hj.bound
  have hc := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (diRegularBudget_nonneg g hY))
    (zero_le_one.trans (one_penalty Y Z W))
  exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hi.bound) hc)
    (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _) (mul_nonneg hc (Real.sqrt_nonneg _)))

theorem eventually_band (w : CuspNormalizer.Data u v)
    (hi : Ticket (Nat.mul_pos hu hv) P Z I a A)
    (hj : Ticket (Nat.mul_pos hu hv) Q W J (fun n => conj (b n)) E)
    (same : Bool) :
    ∀ᶠ j : ℕ in atTop,
      ‖mixedBandPairing w hu hv j g hY I J a b hi.nz hj.nz same‖ ≤ bill g Z W A E := by
  filter_upwards [eventually_ge_atTop (1:ℕ)] with j h
  have ht : 1 ≤ (j:ℝ) := by exact_mod_cast h
  exact band_bound w hi hj (by linarith) same

def ticketCost (g : LogTest Y) (Z W A E : ℝ) :=
  400 * derivativeBudget g * Real.sqrt A * Real.sqrt E + 2 * bill g Z W A E

theorem bill_nn (g : LogTest Y) (hy : 1 ≤ Y) (Z W A E : ℝ) :
    0 ≤ bill g Z W A E := by
  have h := diRegularBudget_nonneg g hy
  have hp := one_penalty Y Z W
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h)
    (zero_le_one.trans hp)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

end
end
end Collisions.Levels
