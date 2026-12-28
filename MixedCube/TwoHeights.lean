module

/- SPDX-License-Identifier: Apache-2.0
   Adapted for two independent heights by OpenAI Codex.
   Source: Goldbach Proofs contributors, CGandGameEngineLearner/goldbach-proofs at
   9477d40ea322195b6f33fc5c2c8621e7e97704b9, via KloostermanComplements,
   Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBound00. -/

public import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBound00

/-! # Two independent exceptional weights in the spectral Cauchy inequality -/

namespace Collisions.Levels
open MeasureTheory Set Filter Erdos287 MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform ClassicalDI ClassicalDI.CorrectedBound DIBilinear DIAverage
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate Topology

def penalty (Y Z W : ℝ) := (max 1 (Y^2/(Z*W)))^(1/4:ℝ)

theorem one_penalty (Y Z W : ℝ) : 1 ≤ penalty Y Z W :=
  Real.one_le_rpow (le_max_left ..) (by norm_num)

set_option maxHeartbeats 1200000 in
theorem two_heights {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (M : H →L[ℂ] H)
    {Y Z W C : ℝ} (hY : 0 < Y) (hZ : 0 < Z) (hW : 0 < W) (hC : 0 ≤ C)
    (f : C(spectrum ℝ M, ℂ)) (r : spectrum ℝ M) (hr : (3 / 16 : ℝ) ≤ r.val)
    (hreg : 1 / 4 ≤ r.val → ‖f r‖ ≤ C * decayingRegularSurfaceWeight r.val)
    (hexc : r.val ∈ IntervalMean.exceptionalBand →
      ‖f r‖ ≤ C * Y ^ (2 * Real.sqrt (1 / 4 - r.val))) :
    ‖f r‖ ≤ (C * penalty Y Z W) *
      growthRootWeight M Z hZ r *
        growthRootWeight M W hW r := by
  by_cases hregular : 1 / 4 ≤ r.val
  · have hs : growthRootWeight M Z hZ r = Real.sqrt (decayingRegularSurfaceWeight r.val) := by
      change Z ^ Real.sqrt (1 / 4 - r.val) * Real.sqrt (decayingRegularSurfaceWeight r.val) = _
      rw [Real.sqrt_eq_zero_of_nonpos (by linarith), Real.rpow_zero, one_mul]
    have ht : growthRootWeight M W hW r = Real.sqrt (decayingRegularSurfaceWeight r.val) := by
      change W ^ Real.sqrt (1 / 4 - r.val) * Real.sqrt (decayingRegularSurfaceWeight r.val) = _
      rw [Real.sqrt_eq_zero_of_nonpos (by linarith), Real.rpow_zero, one_mul]
    change ‖f r‖ ≤ (C * penalty Y Z W) * growthRootWeight M Z hZ r * growthRootWeight M W hW r
    rw [hs, ht, mul_assoc]
    rw [Real.mul_self_sqrt (decayingRegularSurfaceWeight_nonneg _)]
    exact (hreg hregular).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hC (show 1 ≤ penalty Y Z W from one_penalty ..))
      (decayingRegularSurfaceWeight_nonneg _))
  · have hrE : r.val ∈ IntervalMean.exceptionalBand := ⟨hr, lt_of_not_ge hregular⟩
    have hpar := IntervalMean.exceptionalBand_parameter hrE
    have hh := (hexc hrE).trans (mul_le_mul_of_nonneg_left
      (SpectralProbe.exceptional_growth_balance hY hZ hW hpar.1 hpar.2) hC)
    have hd : decayingRegularSurfaceWeight r.val = 1 := by
      simp only [decayingRegularSurfaceWeight, regularSurfaceWeight,
        Real.sqrt_eq_zero_of_nonpos (show r.val - 1 / 4 ≤ 0 by linarith [hrE.2]),
        mul_zero, Real.cosh_zero, add_zero, one_pow, div_one]
    change ‖f r‖ ≤ (C * penalty Y Z W) * growthRootWeight M Z hZ r * growthRootWeight M W hW r
    simp only [growthRootWeight, penalty,
      ContinuousMap.coe_mk, hd, Real.sqrt_one, mul_one]
    convert hh using 1
    ring

set_option maxHeartbeats 1200000 in
theorem bilinear_weights {N : ℕ} (hN : 0 < N) (U : ℝ) (hU : 1 / 4 ≤ U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q Y : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hY : 0 < Y)
    {Z W : ℝ} (hZ : 0 < Z) (hW : 0 < W)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (hsupportI : ∀ᵐ r ∂scalarMeasure (bandLaplacian hN U)
      (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U I a hn0),
        r.val ∈ Icc (3 / 16) U)
    (hsupportJ : ∀ᵐ r ∂scalarMeasure (bandLaplacian hN U)
      (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U J b hm0),
        r.val ∈ Icc (3 / 16) U)
    (x y : Lp ℂ 2 (quotientArea N))
    (hmu : scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) x =
      scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U I a hn0))
    (hnu : scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) y =
      scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U J b hm0))
    (f : C(spectrum ℝ (bandLaplacian hN U), ℂ)) {C : ℝ} (hC : 0 ≤ C)
    (hreg : ∀ r : spectrum ℝ (bandLaplacian hN U), 1 / 4 ≤ r.val →
      ‖f r‖ ≤ C * decayingRegularSurfaceWeight r.val)
    (hexc : ∀ r : spectrum ℝ (bandLaplacian hN U), r.val ∈ IntervalMean.exceptionalBand →
      ‖f r‖ ≤ C * Y ^ (2 * Real.sqrt (1 / 4 - r.val))) :
    ‖inner ℂ x (complexContinuousCalculus (bandLaplacian hN U)
      (bandLaplacian_isSelfAdjoint hN U) f y)‖ ^ 2 ≤
      (C * penalty Y Z W) ^ 2 *
        (Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 +
          IntervalMean.surfaceMass hN Z I (fun n => conj (a n)) hn0) *
        (Real.exp 301000 * (1 + Q / N) * ∑ n ∈ J, ‖b n‖ ^ 2 +
          IntervalMean.surfaceMass hN W J (fun n => conj (b n)) hm0) := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  change scalarMeasure M hM x =
    scalarMeasure M hM (bandCoefficientVector hN U I a hn0) at hmu
  change scalarMeasure M hM y =
    scalarMeasure M hM (bandCoefficientVector hN U J b hm0) at hnu
  let s := growthRootWeight M Z hZ
  let t := growthRootWeight M W hW
  let G := penalty Y Z W
  have hmem : ∀ᵐ r ∂scalarMeasure M hM y, r.val ∈ Icc (3 / 16 : ℝ) U := by
    rw [hnu]
    exact hsupportJ
  have hpt : ∀ᵐ r ∂scalarMeasure M hM y, ‖f r‖ ≤ (C * G) * s r * t r := by
    filter_upwards [hmem] with r hr
    exact two_heights M hY hZ hW hC f r hr.1
      (hreg r) (hexc r)
  have hcs := complexContinuousCalculus_weighted_cauchy M hM f s t (growthRootWeight_pos M Z hZ) x y hpt
  have ha : (∫ r, s r ^ 2 ∂scalarMeasure M hM x) ≤
      Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 +
        IntervalMean.surfaceMass hN Z I (fun n => conj (a n)) hn0 := by
    rw [hmu]
    exact growthRootWeight_column_mass hN U hU Z hZ I a hP hn0 hnP hsupportI
  have hb : (∫ r, t r ^ 2 ∂scalarMeasure M hM y) ≤
      Real.exp 301000 * (1 + Q / N) * ∑ n ∈ J, ‖b n‖ ^ 2 +
          IntervalMean.surfaceMass hN W J (fun n => conj (b n)) hm0 := by
    rw [hnu]
    exact growthRootWeight_column_mass hN U hU W hW J b hQ hm0 hmQ hsupportJ
  have hmass : 0 ≤ Real.exp 301000 * (1 + P / N) * (∑ n ∈ I, ‖a n‖ ^ 2) +
      IntervalMean.surfaceMass hN Z I (fun n => conj (a n)) hn0 := add_nonneg (by positivity) (IntervalMean.surfaceMass_nonneg hN hZ.le I _ hn0)
  have hp := mul_le_mul ha hb (integral_nonneg (fun r => sq_nonneg (t r))) hmass
  apply hcs.trans
  convert mul_le_mul_of_nonneg_left hp (sq_nonneg (C * G)) using 1 <;> ring

end
end
end Collisions.Levels
