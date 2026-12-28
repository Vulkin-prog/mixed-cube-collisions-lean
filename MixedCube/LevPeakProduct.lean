module

public import MixedCube.LevPeakDuet

/-! # Summing the two-column majorant over units -/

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


def singleBill (Z A H U : ℝ) (d : ℕ) := 16*Z^2*A*(H^2+U*d)
def gridBill (Z A H U : ℝ) (d : ℕ) := 4 * (singleBill Z A H U d)^2

theorem single_peaks [NeZero n] (hx : Scope X Z) (hp : 0 ≤ H) (hd : 0 < d)
    (ha : a₁ ≠ 0) (hb : |(a₁:ℝ)| ≤ A)
    (hl : d*A < n) (hu : (n:ℝ) ≤ U) (hX : (U*d)^2 ≤ X^20)
    (k : ℤ) :
    (∑ i : (ZMod n)ˣ, both d (-a₁) (-a₁) (-k) k H i) ≤ singleBill Z A H U d := by
  have hh : d*|((-a₁:ℤ):ℝ)| < n := by
    rw [Int.cast_neg,abs_neg]
    exact lt_of_le_of_lt (by gcongr) hl
  have he := reciprocal_peaks hx hd hp (neg_ne_zero.mpr ha) (neg_ne_zero.mpr ha) hh hh
    (le_trans (by gcongr) hX) (-k) k
  rw [Int.cast_neg,abs_neg] at he
  have hp := (abs_nonneg _).trans hb
  refine he.trans ?_
  unfold singleBill
  gcongr

variable (h : Crossing u v a₁ a₂ H A I₁ I₂)
include h

theorem Crossing.product_bound [NeZero q] [NeZero m] [NeZero n]
    (he : q = n*v) (he' : q = m*u) (hn : n ∣ q) (hm : m ∣ q)
    (hp : 0 < P) (hs : S ⊆ box P)
    (hh : ∀ p ∈ I₁ ×ˢ I₂, 0 ≤ chord u v a₁ a₂ p)
    (hi : ∀ p ∈ I₁ ×ˢ I₂, pitch u v a₁ a₂ p ∈ S)
    (k₁ k₂ : ℤ) (d : ℕ) (s t : ℝ) :
    ‖rawSquare q S (scaled (duetFreq u v a₁ a₂ I₁ I₂ d k₁ k₂) s) t‖ ≤
      (2*((1+|s|)*(1+|t|))^2)^2 *
      ∑ z : (ZMod q)ˣ, both d (-a₁) (-a₁) (-k₁) k₁ H (ZMod.unitsMap hn z) *
        both d (-a₂) (-a₂) (-k₂) k₂ H (ZMod.unitsMap hm z) := by
  rw [raw_expanded,scaled_conj,duet_conj,mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun z _ => ?_)
  rw [norm_mul]
  have hl := h.line_bound he he' hn hm hp hs hh hi (-k₁) (-k₂) d (-s) t z
  have hr := h.line_bound he he' hn hm hp hs hh hi k₁ k₂ d s t z⁻¹
  rw [abs_neg] at hl
  rw [map_inv,map_inv] at hr
  refine (mul_le_mul hl hr (norm_nonneg _) ((norm_nonneg _).trans hl)).trans_eq ?_
  rw [both,both]
  ring

end
end
end Collisions.Levels
