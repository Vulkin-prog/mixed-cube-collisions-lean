module

public import MixedCube.LevFlat

/-! # Two applications of summation by parts on a rectangle -/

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


def stripe (I : Finset ℕ) (x y t b : ℝ) (i : ℕ) :=
  ∑ j ∈ I, logPhase t (x*i+y*j) * phase (j*b)

theorem Flat.stripe_norm (h : Flat I₁ I₂ P x y) (hp : 0 < P) (hh : 0 ≤ H)
    (hj : Row H I₂) (hi : i ∈ I₁) (t b : ℝ) :
    ‖stripe I₂ x y t b i‖ ≤ (1+|t|)*amplifier H b := by
  refine hj.abel hh zero_le_one (abs_nonneg _) _ (fun j _ => (logPhase_norm ..).le) ?_
    (h.transpose.length hp ⟨_,hi⟩) b
  intro j hj hj'
  simpa only [add_comm (y*_) (x*_)] using h.transpose.first hp hj hj' hi t

theorem Flat.stripe_diff (h : Flat I₁ I₂ P x y) (hp : 0 < P) (hh : 0 ≤ H)
    (hj : Row H I₂) (hi : i ∈ I₁) (hi' : i+1 ∈ I₁) (t b : ℝ) :
    ‖stripe I₂ x y t b (i+1)-stripe I₂ x y t b i‖ ≤
      ((2*|t|+|t|^2)*amplifier H b)*(|x|/P) := by
  simp only [stripe,← sum_sub_distrib,← sub_mul]
  rw [show (2*|t|+|t|^2)*amplifier H b*(|x|/P) =
    (|t| * (|x|/P)+(|t|+|t|^2)*(|x|/P))*amplifier H b by ring]
  exact hj.abel hh (by positivity) (by positivity) _ (fun j hj => h.first hp hi hi' hj t)
    (fun j hj hj' => h.mixed hp hi hi' hj hj' t) (h.transpose.length hp ⟨_,hi⟩) b

theorem Flat.grid (h : Flat I₁ I₂ P x y) (hp : 0 < P) (hh : 0 ≤ H)
    (hi : Row H I₁) (hj : Row H I₂) (t a b : ℝ) :
    ‖∑ p ∈ I₁ ×ˢ I₂, logPhase t (x*p.1+y*p.2) * phase (p.1*a+p.2*b)‖ ≤
      2*(1+|t|)^2*(amplifier H a * amplifier H b) := by
  have ha := amp_nn hh a
  have hb := amp_nn hh b
  rcases I₂.eq_empty_or_nonempty with h₂|h₂
  · rw [h₂,product_empty,sum_empty,norm_zero];positivity
  have he : (∑ p ∈ I₁ ×ˢ I₂, logPhase t (x*p.1+y*p.2) * phase (p.1*a+p.2*b)) =
      ∑ i ∈ I₁, stripe I₂ x y t b i * phase (i*a) := by
    rw [sum_product]
    refine sum_congr rfl fun i _ => ?_
    rw [stripe,sum_mul]
    exact sum_congr rfl fun j _ => by rw [FreeNumerator.phase_add];ring
  rw [he]
  refine (hi.abel hh (by positivity) (by positivity) _
    (fun i hi => h.stripe_norm hp hh hj hi t b) (fun i hi hi' => h.stripe_diff hp hh hj hi hi' t b)
    (h.length hp h₂) a).trans ?_
  convert mul_le_mul_of_nonneg_right (show 1+|t|+(2*|t|+|t|^2) ≤ 2*(1+|t|)^2 by
    nlinarith [abs_nonneg t]) (mul_nonneg ha hb) using 1
  ring

end
end
end Collisions.Levels
