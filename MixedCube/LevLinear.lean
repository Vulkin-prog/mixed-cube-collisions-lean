module

public import MixedCube.LevDyadicAbel

/-! # Logarithmic phase identities and coefficient transport -/

namespace Collisions.Levels
open MeasureTheory Filter Erdos287 MaassPoincare KuznetsovRadial SpectralResolution BesselTransform ClassicalDI ClassicalDI.CorrectedBound DIBilinear DIAverage IntervalMean DoubleHeight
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
open FreeNumerator (Segment Logs phase box upto cover cover_mem cover_pos mem_box circ
  phase_add phase_sub phase_neg phase_norm phase_nat_mul)


def scaled (α : ℕ → ℂ) (s : ℝ) (i : ℕ) := α i * logPhase s i

theorem phase_merge (s t x : ℝ) :
    logPhase s x * logPhase t x = logPhase (s+t) x := by
  unfold logPhase unitPhase
  rw [← Complex.exp_add]
  push_cast
  congr 1;ring

theorem phase_flip (s x : ℝ) : conj (logPhase s x) = logPhase (-s) x := by
  unfold logPhase unitPhase
  simp [← Complex.exp_conj]

theorem scaled_conj (α : ℕ → ℂ) (s : ℝ) :
    (fun i => conj (scaled α s i)) = scaled (fun i => conj (α i)) (-s) := by
  ext1 i
  simp only [scaled,map_mul,phase_flip]

theorem scaled_norm (α : ℕ → ℂ) (s : ℝ) (i : ℕ) :
    ‖scaled α s i‖ = ‖α i‖ := by rw [scaled,norm_mul,logPhase_norm,mul_one]

theorem one_sum (s t : ℝ) : 1+|s+t| ≤ (1+|s|)*(1+|t|) := by
  nlinarith [abs_add_le s t,mul_nonneg (abs_nonneg s) (abs_nonneg t)]

end
end
end Collisions.Levels
