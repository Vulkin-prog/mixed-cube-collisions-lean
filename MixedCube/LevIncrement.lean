module

public import MixedCube.LevRates

/-! # Two finite differences of a logarithmic phase -/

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
variable {r i : ℕ} {a₄ : ℤ} {S₂ S₃ : Finset (ℕ × ℕ)} {f₂ : ℕ × ℕ → ℕ}
    {a₂' : ℕ × ℕ → ℂ} {i₁ i₂ : ℕ} {p₁ p₂ : ℕ × ℕ} {I₁ I₂ : Finset ℕ}
    {B F M G : ℝ}
open FreeNumerator (Segment Logs phase box upto cover cover_mem cover_pos mem_box circ
  phase_add phase_sub phase_neg phase_norm phase_nat_mul)


theorem phase_variation (hp : 0 < P) (hx : P ≤ x) (hy : P ≤ y) (t : ℝ) :
    ‖logPhase t x - logPhase t y‖ ≤ |t| * |x-y|/P := by
  wlog he : y ≤ x generalizing x y
  · rw [norm_sub_rev,abs_sub_comm];exact this hy hx (by linarith)
  have hy' := hp.trans_le hy
  have hx' := hp.trans_le hx
  refine (norm_logPhase_sub_le t hy' he).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr he),mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← Real.log_div hx'.ne' hy'.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [div_sub_one hy'.ne']
  gcongr

theorem phase_product (hx : 0 < x) (hy : 0 < y) (t : ℝ) :
    logPhase t (x*y) = logPhase t x * logPhase t y := by
  unfold logPhase unitPhase
  rw [Real.log_mul hx.ne' hy.ne',← Complex.exp_add]
  push_cast
  congr 1;ring

theorem phase_rectangle (hp : 0 < P) (hx : P ≤ x) (hy : P ≤ y)
    (hu : P ≤ U) (hv : P ≤ V) (he : x+V = y+U) (t : ℝ) :
    ‖(logPhase t V - logPhase t U) - (logPhase t y - logPhase t x)‖ ≤
      (|t|+|t|^2) * (|y-x|/P) * (|U-x|/P) := by
  have hh : x*V-y*U = -(y-x)*(U-x) := by linear_combination x*he
  have hl := phase_variation (sq_pos_of_pos hp)
    (show P^2 ≤ x*V by rw [sq];gcongr; linarith)
    (show P^2 ≤ y*U by rw [sq];gcongr; linarith) t
  rw [phase_product (hp.trans_le hx) (hp.trans_le hv),phase_product (hp.trans_le hy)
    (hp.trans_le hu),hh,abs_mul,abs_neg] at hl
  have hm := mul_le_mul (phase_variation hp hy hx t) (phase_variation hp hu hx t)
    (norm_nonneg _) (by positivity)
  rw [← norm_mul] at hm
  rw [← one_mul ‖_‖,← logPhase_norm t x,← norm_mul]
  convert (norm_add_le ..).trans (add_le_add hl hm) using 2
  · ring
  ring

end
end
end Collisions.Levels
