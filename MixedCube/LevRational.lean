module

public import MixedCube.LevPeakLine
public import MixedCube.LevPayout

/-! # The rational column at height level divided by denominator -/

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


def rationalBill (N : ℕ) (Z P Y t : ℝ) :=
  envelope N P Y (2*P) (16*Z^2*((2*P)^2+100000*(P*N))*(1+|t|)^2)

theorem rational_ticket (hx : Scope X Z) (hN : 0 < N) (hp : 0 < P) (hs : Segment P S)
    (hd : 0 < d) (hdN : d < N) (hy : 1 ≤ Y) (hdy : Y*d ≤ N)
    (hX : (100000*(P*N))^2 ≤ X^20) (k : ℤ) (s : ℝ) :
    Ticket hN P Y (natCarrier S) (natCoefficient (scaled (rational k d) s))
      (rationalBill N Z P Y s) := by
  refine paid hN hp hy hs.sub ?_ (by positivity) ?_
  · simpa only [scaled_norm,rational,phase_norm,one_pow,sum_const,nsmul_eq_mul,mul_one] using
      (Nat.cast_le.mpr (card_le_card hs.sub)).trans (FreeNumerator.card_box hp.le)
  intro c hc t
  have he : ((positive hN*c:ℕ+):ℝ)*d ≤ 100000*(P*N) := by
    refine (mul_le_mul_of_nonneg_right (modulus_high hN hc) (Nat.cast_nonneg d)).trans ?_
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdy hp.le) (by norm_num)
  have hc' : d < ((positive hN*c:ℕ+):ℕ) := hdN.trans_le
    (Nat.le_mul_of_pos_right _ c.pos)
  refine (raw_peak hx hp hs hd hc' ((pow_le_pow_left₀ (by positivity) he 2).trans hX)
    k s t).trans ?_
  gcongr

theorem rational_right (hx : Scope X Z) (hN : 0 < N) (hp : 0 < P) (hs : Segment P S)
    (hd : 0 < d) (hdN : d < N) (hy : 1 ≤ Y) (hdy : Y*d ≤ N)
    (hX : (100000*(P*N))^2 ≤ X^20) (k : ℤ) (s : ℝ) :
    Ticket hN P Y (natCarrier S)
      (fun n => conj (natCoefficient (scaled (rational k d) s) n))
      (rationalBill N Z P Y s) := by
  have hh := rational_ticket hx hN hp hs hd hdN hy hdy hX (-k) (-s)
  have he : (fun n => conj (natCoefficient (scaled (rational k d) s) n)) =
      natCoefficient (scaled (rational (-k) d) (-s)) := by
    exact (congrArg natCoefficient ((scaled_conj (rational k d) s).trans
      (by rw [rational_conj])))
  rw [he]
  simpa only [rationalBill,abs_neg] using hh

end
end
end Collisions.Levels
