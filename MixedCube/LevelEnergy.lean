module

/- SPDX-License-Identifier: Apache-2.0
   Adapted for two independent heights by OpenAI Codex.
   Source: Goldbach Proofs contributors, CGandGameEngineLearner/goldbach-proofs at
   9477d40ea322195b6f33fc5c2c8621e7e97704b9, via KloostermanComplements,
   Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMean03. -/

public import MixedCube.TwoColumns

/-! # A single positive level controlled by the ordinary geometric sum -/

namespace Collisions.Levels
open MeasureTheory Set Filter Erdos287 MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform ClassicalDI ClassicalDI.CorrectedBound DIBilinear DIAverage IntervalMean
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate Topology

variable {N u v : ℕ} {Y Z W P Q A E : ℝ} {a b : ℤ → ℂ}
  {I J : Finset ℤ} {S T : Finset ℕ} {α β : ℕ → ℂ}


open SpectralProbe.ExchangeBudget

def energy (hN : 0 < N) (P Y : ℝ) (I : Finset ℤ) (a : ℤ → ℂ) (hn : ∀ n ∈ I, n ≠ 0) :=
  Real.exp 301000 * (1 + P/N) * coefficientMass I a + surfaceMass hN Y I a hn

def square (hN : 0 < N) (hY : 1 ≤ Y) (I : Finset ℤ) (a : ℤ → ℂ) (hn : ∀ n ∈ I, n ≠ 0) :=
  physicalBilinear (Tests.logTest Y hY) (zero_lt_one.trans_le hY) ⟨N,hN⟩ I
    (fun n => conj (a n)) (fun n => conj (a n)) hn

def regularCost (Y : ℝ) := 2 * Real.exp 301200 * (1 + Real.log (2 * Y)) * 10^13

theorem single_level (hN : 0 < N) (hY : 1 ≤ Y) (hP : 0 < P) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n.natAbs:ℝ) ≤ 2*P) :
    surfaceMass hN Y I a (fun n h => (hn n h).ne') ≤
      16*(regularCost Y * (1+P/N) * coefficientMass I a +
          ‖square hN hY I a (fun n h => (hn n h).ne')‖) := by
  let L : ℕ+ := ⟨N,hN⟩
  let g := Tests.logTest Y hY
  let c n := conj (a n)
  have hn0 : ∀ n ∈ I, n ≠ 0 := fun n h => (hn n h).ne'
  apply ge_of_tendsto
    (tendsto_const_nhds.mul (tendsto_const_nhds.add
      (bandTracePairing_tendsto g hY L I c c hn hn0).norm))
  filter_upwards [eventually_ge_atTop (1:ℕ)] with j hj
  have ht : 1/4 ≤ (j:ℝ) := by
    have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
    linarith
  have hp := surfaceMass_le_source_pairing hN j ht Y hY I a hn0
  have hb : ‖Signed.spectralError g hY L j I c c hn0‖ ≤
      regularCost Y * (1+P/N) * coefficientMass I a := by
    have hm := coefficientMass_nonneg I a
    refine (Ordinary.norm_spectralError_le g hY L j I c c hP hn hnP hm
      (coefficientMass_conj I a) (coefficientMass_conj I a)).trans ?_
    have hl := Real.log_nonneg (show 1 ≤ 2*Y by linarith)
    unfold regularCost
    dsimp [L]
    gcongr
    exact (Tests.logTest_derivativeBudget Y hY).trans (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add
    ((Complex.re_le_norm _).trans hb) (Complex.re_le_norm _)) (by norm_num : (0:ℝ) ≤ 16))
  rw [bandTracePairing_partition _ hY L j ht]
  simp only [c, Complex.sub_re,Complex.neg_re,Complex.conj_conj]
  convert hp using 1
  dsimp [L,g]
  ring

end
end
end Collisions.Levels
