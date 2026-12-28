module

/- SPDX-License-Identifier: Apache-2.0
   Adapted for two independent heights by OpenAI Codex.
   Source: Goldbach Proofs contributors, CGandGameEngineLearner/goldbach-proofs at
   9477d40ea322195b6f33fc5c2c8621e7e97704b9, via KloostermanComplements,
   Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMean02. -/

public import MixedCube.LevOrdinary

/-! # Separate the smooth ordinary test on arbitrary weighted supports -/

namespace Collisions.Levels
open MeasureTheory Set Filter Erdos287 MaassPoincare KuznetsovRadial SpectralResolution BesselTransform ClassicalDI ClassicalDI.CorrectedBound DIBilinear DIAverage IntervalMean DoubleHeight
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

def rawSquare (q : ℕ) [NeZero q] (S : Finset ℕ) (α : ℕ → ℂ) (t : ℝ) :=
  ∑ n ∈ S, ∑ m ∈ S,
    ((conj (α n) * logPhase t n) * (α m * logPhase t m)) *
      star (Kloosterman.sum q n m)

def twistWeight (q₀ : ℕ+) (Y : ℝ) (t : ℝ) :=
  (((q₀:ℕ):ℂ)⁻¹) * Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q₀)

def frequencyTerm (q₀ : ℕ+) (Y : ℝ) (α : ℕ → ℂ) (n m : ℕ) (t : ℝ) :=
  α m * conj (α n) * IntervalMean.positiveKloostermanCoefficient q₀ n m *
    (Tests.densityFourierDensity t * unitPhase (t * testMellinCenter Y q₀) *
      logPhase (t/2) n * logPhase (t/2) m)

theorem term_integrable (q₀ : ℕ+) (Y : ℝ) (α : ℕ → ℂ) (n m : ℕ) :
    Integrable (frequencyTerm q₀ Y α n m) :=
  (phi_fourier_integrable Y q₀ n m).const_mul _

theorem term_sum (q₀ : ℕ+) (Y : ℝ) (S : Finset ℕ) (α : ℕ → ℂ) (t : ℝ) :
    (∑ n ∈ S, ∑ m ∈ S, frequencyTerm q₀ Y α n m t) =
      twistWeight q₀ Y t * rawSquare q₀ S α (t/2) := by
  simp only [rawSquare,mul_sum]
  refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
  unfold twistWeight frequencyTerm IntervalMean.positiveKloostermanCoefficient
    SpectralProbe.positiveKloostermanCoefficient
  simp only [Int.cast_natCast]
  ring

theorem ordinary_integral (hy : 0 < Y) (hs : ∀ i ∈ S, 0 < i)
    (q₀ : ℕ+) (α : ℕ → ℂ) :
    ordinary q₀ Y S α = ∫ t : ℝ, twistWeight q₀ Y t * rawSquare q₀ S α (t/2) := by
  simp_rw [← term_sum]
  rw [integral_finsetSum _ (fun n _ => integrable_finsetSum _ (fun m _ =>
    term_integrable q₀ Y α n m))]
  refine sum_congr rfl fun n hn => ?_
  rw [integral_finsetSum _ (fun m _ => term_integrable q₀ Y α n m)]
  refine sum_congr rfl fun m hm => ?_
  unfold frequencyTerm
  rw [phi_fourier_separation hy (by exact_mod_cast hs n hn) (by exact_mod_cast hs m hm) q₀,
    integral_const_mul]

end
end
end Collisions.Levels
