module

public import MixedCube.LevRaw
public import MixedCube.LevLinear

/-! # A rational additive coefficient with two logarithmic twists -/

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


theorem line_peak (hp : 0 < P) (hs : Segment P S) (k : ℤ) (d : ℕ) (s t : ℝ)
    (u : (ZMod q)ˣ) :
    ‖line S (scaled (rational k d) s) t (loc u)‖ ≤
      ((1+|s|)*(1+|t|))*peakAt d (-1) k (2*P) u := by
  let x := turn q d (-1) k (rep u)
  have he : line S (scaled (rational k d) s) t (loc u) =
      ∑ i ∈ S, logPhase (s+t) i * phase (i*x) := by
    refine sum_congr rfl fun i _ => ?_
    have hx : (i:ℝ)*x = i*(k/(d:ℝ)) + i*loc u := by
      unfold x turn loc
      push_cast;ring
    rw [scaled,rational,hx,FreeNumerator.phase_add,← phase_merge]
    ring
  rw [he]
  have hb := amp_nn (by positivity : 0 ≤ 2*P) x
  refine (modulate_segment hp hs (α:=fun i => phase (i*x)) hb ?_ (s+t)).trans
    (mul_le_mul_of_nonneg_right (one_sum s t) hb)
  intro I _ hI
  exact peak_segment hp hI x

theorem raw_peak [NeZero q] (hx : Scope X Z) (hp : 0 < P) (hs : Segment P S)
    (hd : 0 < d) (hdq : d < q) (hq : ((q:ℝ)*d)^2 ≤ X^20)
    (k : ℤ) (s t : ℝ) :
    ‖rawSquare q S (scaled (rational k d) s) t‖ ≤
      (16*Z^2*((2*P)^2+q*(d:ℝ))*(1+|s|)^2)*(1+|t|)^4 := by
  let C := (1+|s|)*(1+|t|)
  have hh : d*|((-1:ℤ):ℝ)| < q := by simpa using hdq
  have he := reciprocal_peaks hx hd (by positivity : 0 ≤ 2*P)
    (by decide : (-1:ℤ) ≠ 0) (by decide : (-1:ℤ) ≠ 0) hh hh hq (-k) k
  simp only [Int.cast_neg,Int.cast_one,abs_neg,abs_one,mul_one] at he
  rw [raw_expanded,scaled_conj,rational_conj]
  refine (norm_sum_le ..).trans ?_
  have h (u : (ZMod q)ˣ) :
      ‖line S (scaled (rational (-k) d) (-s)) t (loc u) *
        line S (scaled (rational k d) s) t (loc u⁻¹)‖ ≤ C^2 * both d (-1) (-1) (-k) k (2*P) u := by
    rw [norm_mul,both,pow_two,mul_mul_mul_comm]
    have hu := line_peak hp hs (-k) d (-s) t u
    rw [abs_neg] at hu
    exact mul_le_mul hu (line_peak hp hs k d s t u⁻¹) (norm_nonneg _) ((norm_nonneg _).trans hu)
  refine (sum_le_sum (fun i _ => h i)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
  unfold C
  rw [mul_pow,mul_comm ((1+|s|)^2 * _),← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) (by decide : 2 ≤ 4)) (by positivity)

end
end
end Collisions.Levels
