module

/- SPDX-License-Identifier: Apache-2.0
   Adapted for two independent heights by OpenAI Codex.
   Source: Goldbach Proofs contributors, CGandGameEngineLearner/goldbach-proofs at
   9477d40ea322195b6f33fc5c2c8621e7e97704b9, via KloostermanComplements,
   Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBound01. -/

public import MixedCube.LevTrace

/-! # Pass to the same-sign formula at a single pair of cusps -/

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


theorem Ticket.nat_hi (h : Ticket hN P Z (natCarrier S) (natCoefficient α) A)
    (n : ℕ) (hn : n ∈ S) : (n:ℝ) ≤ 2*P := by
  simpa only [Int.natAbs_natCast] using h.supports (n:ℤ) (Finset.mem_image_of_mem Int.ofNat hn)

theorem Ticket.nat_reg (h : Ticket hN P Z (natCarrier S) (natCoefficient α) A) :
    (1+P/N) * (∑ n ∈ S, ‖α n‖^2) ≤ A := by
  simpa only [coefficientMass,natCoefficient_energy] using h.regular

set_option maxHeartbeats 800000 in
theorem positive_geometry (hu' : 1 < u) (hc : u.Coprime v)
    (hi : Ticket (Nat.mul_pos hu hv) P Z (natCarrier S) (natCoefficient α) A)
    (hj : Ticket (Nat.mul_pos hu hv) Q W (natCarrier T) (fun n => conj (natCoefficient β n)) E)
    (hs : ∀ i ∈ S, 0 < i) (ht : ∀ i ∈ T, 0 < i) (g : LogTest Y) (hy : 1 ≤ Y) :
    ‖sameSignMixedGeometry hu hv S T (fun i => conj (α i)) β hs ht g
        (zero_lt_one.trans_le hy)‖ ≤ ticketCost g Z W A E := by
  let w := CuspNormalizer.cuspData _ _ hc
  let : NeZero (u*v) := ⟨(Nat.mul_pos hu hv).ne'⟩
  have hb : Ticket (Nat.mul_pos hu hv) Q W (natCarrier T) (natCoefficient (fun i => conj (β i))) E := hj
  have hh := mixedHolomorphicPairing_bound w hu g S T (fun i => conj (α i)) β
    hi.scale hj.scale hs ht hi.nat_hi hb.nat_hi
  have htend := band_sameSign_mixed_columns_trace w hu' hv S T (fun i => conj (α i)) β hs ht g hy
  simp_rw [natBandColumn_eq _ _ S (fun n => conj (α n)) hs,
    natBandColumn_eq _ _ T β ht,natCoefficient_conj] at htend
  apply le_of_tendsto htend.norm
  filter_upwards [eventually_band (hu:=hu) (hv:=hv) (g:=g) (hY:=hy) w hi hj true] with j h
  have ha := hi.nat_reg
  have he := hb.nat_reg
  simp only [Complex.norm_conj] at hh he
  have hc' := derivativeBudget_nonneg g
  have hh' := hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ha)
    (by positivity)) (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _) (by positivity))
  exact (norm_sub_le _ _).trans (add_le_add hh'
    (h.trans (by linarith [bill_nn g hy Z W A E])))

end
end
end Collisions.Levels
