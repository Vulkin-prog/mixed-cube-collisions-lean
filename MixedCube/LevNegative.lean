module

/- SPDX-License-Identifier: Apache-2.0
   Adapted for two independent heights by OpenAI Codex.
   Source: Goldbach Proofs contributors, CGandGameEngineLearner/goldbach-proofs at
   9477d40ea322195b6f33fc5c2c8621e7e97704b9, via KloostermanComplements,
   Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBound01. -/

public import MixedCube.LevTrace

/-! # Pass to the opposite-sign formula with the same two energies -/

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


set_option maxHeartbeats 800000 in
theorem negative_geometry (hu' : 1 < u) (hc : u.Coprime v)
    (hi : Ticket (Nat.mul_pos hu hv) P Z I a A)
    (hj : Ticket (Nat.mul_pos hu hv) Q W J (fun n => conj (b n)) E)
    (hs : ∀ i ∈ I, i < 0) (ht : ∀ i ∈ J, 0 < i) (g : LogTest Y) (hy : 1 ≤ Y) :
    ‖mixedOppositeRawGeometry hu hv I J (fun n => conj (a n)) b hs ht g
        (zero_lt_one.trans_le hy)‖ ≤ ticketCost g Z W A E := by
  let w := CuspNormalizer.cuspData _ _ hc
  have htend := DoubleHeight.band_opposite_mixed_bilinear_trace w hu' hv I J (fun n => conj (a n))
    b hs ht g (zero_lt_one.trans_le hy)
  have he : ‖DoubleHeight.mixedOppositeBilinearGeometry hu hv I J (fun n => conj (a n)) b hs ht g
        (zero_lt_one.trans_le hy)‖ ≤ bill g Z W A E := by
    exact le_of_tendsto htend.norm (eventually_band (hu:=hu) (hv:=hv) (g:=g) (hY:=hy) w hi hj false)
  rw [mixedOppositeRawGeometry_eq,norm_smul,Real.norm_of_nonneg (by positivity)]
  have hh := derivativeBudget_nonneg g
  exact (mul_le_mul (by linarith [Real.pi_lt_four] : Real.pi/2 ≤ 2) he
    (norm_nonneg _) (by norm_num)).trans (le_add_of_nonneg_left (by positivity))

end
end
end Collisions.Levels
