module

public import MixedCube.LevRational

/-! # A compact majorant and its Mellin moments -/

namespace Collisions.Levels
open MeasureTheory Filter Erdos287 MaassPoincare KuznetsovRadial SpectralResolution BesselTransform ClassicalDI ClassicalDI.CorrectedBound DIBilinear DIAverage IntervalMean DoubleHeight PairPrimeMoment
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate Topology

variable {N u v : ℕ} {Y Z W P Q A E : ℝ} {a b : ℤ → ℂ}
  {I J : Finset ℤ} {S T : Finset ℕ} {α β : ℕ → ℂ}

open SpectralProbe.ExchangeBudget
variable {hN : 0 < N} {hv : 0 < v} {hu : 0 < u} {hY : 1 ≤ Y} {g : LogTest Y}

variable {C D H L U V X R t s : ℝ} {c q d j m n : ℕ} {a₁ a₂ k₁ k₂ : ℤ}
variable {q₀ c₀ N₀ : ℕ+}
open Finset
open IntervalMean (logPhase logPhase_norm unitPhase unitPhase_norm)
variable {x y : ℝ} {a₃ k₃ : ℤ}

open scoped FourierTransform SchwartzMap
def cutoff (x : ℝ) := DICutoff.phi DICutoff.order x
def den (t : ℝ) := typeISecondLogPhiDensity DICutoff.order t
def weight (x : ℝ) := cutoff x / x

theorem cutoff_nonzero (h : cutoff x ≠ 0) : 1/2 < x ∧ x < 5 :=
  ⟨lt_of_not_ge (fun he => h (DICutoff.phi_eq_zero_left he)),
   lt_of_not_ge (fun he => h (DICutoff.phi_eq_zero_right he))⟩

theorem weight_nn (x : ℝ) : 0 ≤ weight x := by
  by_cases hx : cutoff x = 0
  · simp [weight,hx]
  exact div_nonneg (DICutoff.phi_bounds ..).1 (by linarith [(cutoff_nonzero hx).1])

theorem weight_dyad (hx : 1 ≤ x) (hx' : x ≤ 2) : 1/2 ≤ weight x := by
  rw [weight,cutoff,DICutoff.phi_eq_one (Set.mem_Icc.mpr ⟨hx,by linarith⟩)]
  exact one_div_le_one_div_of_le (by linarith) hx'

def toll : ℝ := ∫ t : ℝ, (1+|t|)^12*‖den t‖

theorem toll_nn : 0 ≤ toll := integral_nonneg fun _ => by positivity

theorem den_int : Integrable den :=
  (𝓕 (typeISecondLogPhiSchwartz DICutoff.order)).integrable

theorem toll_int : Integrable (fun t : ℝ => (1+|t|)^12*‖den t‖) := by
  let f := 𝓕 (typeISecondLogPhiSchwartz DICutoff.order)
  have he : Continuous den := f.continuous
  have hc : Continuous (fun t : ℝ => (1+|t|)^12*‖den t‖) := by fun_prop
  refine ((den_int.norm.add (f.integrable_pow_mul volume 12)).const_mul
      ((2:ℝ)^11)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hh : (1+|t|)^12 ≤ (2:ℝ)^11*(1+|t|^12) := by
    simpa only [one_pow] using add_pow_le zero_le_one (abs_nonneg t) 12
  refine (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans_eq ?_
  simp only [Pi.add_apply,Real.norm_eq_abs]
  change _ = (2:ℝ)^11*(‖den t‖ + |t|^12*‖den t‖)
  ring

end
end
end Collisions.Levels
