module

public import MixedCube.LevArch

/-! # Separating the logarithmic phase of the smooth modulus weight -/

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
variable {w : MixedModulus u v} {minus : Bool}

def rad (t : ℝ) := Real.pi*t
def pivot (P Q t : ℝ) := unitPhase (-rad t * Real.log (P*Q))
def Arch.test (h : Arch u C P Q Y) (t : ℝ) : LogTest Y :=
  (typeISecondWideBump DICutoff.order Y h.high).mellinTwist (2 * rad t)

theorem Arch.logarithm (h : Arch u C P Q Y) (w : MixedModulus u v) (hm : 0 < m)
    (hn : 0 < n) (minus : Bool) :
    Real.log (base w / C) = (Real.log n + Real.log m - Real.log (P*Q))/2 -
      Real.log (Y*mixedPhysicalArgument n (freq minus m) w) := by
  have he := congrArg Real.log (h.ratio w m n minus)
  have hc := h.cp
  have hp := h.pp
  have hq := h.qp
  have hb := base_pos w
  have hi := h.yp
  have ha := mixedPhysicalArgument_pos h.up (by exact_mod_cast hn.ne' : (n:ℤ) ≠ 0)
    (freq_ne minus hm) w
  rw [Real.log_mul (by positivity) (by positivity),Real.log_div (by positivity : Real.sqrt ((n:ℝ)*m) ≠ 0) (by positivity),
    Real.log_sqrt (by positivity),Real.log_sqrt (by positivity),
    Real.log_mul (by positivity : (n:ℝ) ≠ 0) (by positivity)] at he
  linarith

theorem Arch.factor (h : Arch u C P Q Y) (w : MixedModulus u v) (hm : 0 < m)
    (hn : 0 < n) (minus : Bool) (t : ℝ) :
    geometricMellinPhase t (base w / C) *
      (typeISecondWideBump DICutoff.order Y h.high).physical
        (mixedPhysicalArgument n (freq minus m) w) =
    pivot P Q t * logPhase (rad t) m * logPhase (rad t) n *
      (h.test t).physical (mixedPhysicalArgument n (freq minus m) w) := by
  have ha := mixedPhysicalArgument_pos h.up (by exact_mod_cast hn.ne' : (n:ℤ) ≠ 0)
    (freq_ne minus hm) w
  rw [Arch.test,LogTest.mellinTwist_physical _ _ h.yp ha,← mul_assoc]
  refine congrArg (· * _) ?_
  unfold geometricMellinPhase pivot logPhase unitPhase rad
  rw [h.logarithm w hm hn minus,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  push_cast
  congr 1;ring

theorem Arch.budget (h : Arch u C P Q Y) (t : ℝ) :
    derivativeBudget (h.test t) ≤ 448*(1+|2*rad t|)^6*fixedSourceConstant^2 := by
  refine (derivativeBudget_mellinTwist ..).trans ?_
  exact mul_le_mul_of_nonneg_left (typeISecondWideBump_budget h.high) (by positivity)

end
end
end Collisions.Levels
