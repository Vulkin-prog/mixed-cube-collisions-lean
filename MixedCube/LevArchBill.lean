module

public import MixedCube.LevArchPhase

/-! # A uniform integrable weight for both modulated columns -/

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

def costConstant : ℝ := (400+4*Real.exp 200)*448*fixedSourceConstant^2*8^12

theorem cost_nn : 0 ≤ costConstant := by unfold costConstant; positivity

theorem rad_cost (t : ℝ) : 1+|2*rad t| ≤ 8*(1+|t|) ∧ 1+|rad t| ≤ 8*(1+|t|) := by
  simp only [rad,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
  constructor <;> nlinarith [Real.pi_lt_four,abs_nonneg t]

def totalCost (Y Z W A E : ℝ) :=
  costConstant*(1+Real.log (2*Y))*penalty Y Z W * Real.sqrt A * Real.sqrt E

theorem Arch.estimate (h : Arch u C P Q Y) (Z W A E t : ℝ) :
    ticketCost (h.test t) Z W (A*(1+|rad t|)^4) (E*(1+|rad t|)^4) ≤
      totalCost Y Z W A E*(1+|t|)^12 := by
  let d := derivativeBudget (h.test t)
  let r := 1+|rad t|
  have hr : 0 ≤ r := by unfold r; positivity
  have hd : 0 ≤ d := derivativeBudget_nonneg _
  have hz := one_penalty Y Z W
  have hm := Real.log_nonneg (show 1 ≤ 2*Y by linarith [h.one])
  have he (K : ℝ) : Real.sqrt (K*r^4) = Real.sqrt K*r^2 := by
    rw [Real.sqrt_mul' _ (by positivity),show r^4 = (r^2)^2 by ring,Real.sqrt_sq (by positivity)]
  have hs : d*r^4 ≤ (448*fixedSourceConstant^2*8^12)*(1+|t|)^12 := by
    have hh := rad_cost t
    refine (mul_le_mul (h.budget t) (pow_le_pow_left₀ hr hh.2 4) (by positivity)
      (by positivity)).trans ?_
    have ht : 1 ≤ 1+|t| := by simp
    calc
      _ ≤ 448*(8*(1+|t|))^6*fixedSourceConstant^2*(8*(1+|t|))^4 := by gcongr; exact hh.1
      _ = 448*fixedSourceConstant^2*(8*(1+|t|))^10 := by ring
      _ ≤ 448*fixedSourceConstant^2*(8*(1+|t|))^12 := by gcongr <;> linarith
      _ = _ := by ring
  have hb : 400+4*Real.exp 200*(1+Real.log (2*Y))*penalty Y Z W ≤
      (400+4*Real.exp 200)*(1+Real.log (2*Y))*penalty Y Z W := by
    nlinarith [mul_nonneg hm (by linarith : 0 ≤ penalty Y Z W)]
  have hg := mul_le_mul hb hs (by positivity)
    (mul_nonneg (by positivity) (zero_le_one.trans hz))
  unfold ticketCost bill totalCost costConstant
  change _ * Real.sqrt (A*r^4) * Real.sqrt (E*r^4) + 2*(_ * Real.sqrt (A*r^4) * Real.sqrt (E*r^4)) ≤ _
  rw [he,he]
  convert mul_le_mul_of_nonneg_right hg (show 0 ≤ Real.sqrt A*Real.sqrt E by positivity) using 1
    <;> ring

end
end
end Collisions.Levels
