module

public import MixedCube.LevDuet

/-! # A pointwise product bound at the two quotient moduli -/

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


variable (h : Crossing u v a₁ a₂ H A I₁ I₂)
include h

theorem Crossing.line_bound [NeZero q] [NeZero m] [NeZero n]
    (he : q = n*v) (he' : q = m*u) (hn : n ∣ q) (hm : m ∣ q)
    (hp : 0 < P) (hs : S ⊆ box P)
    (hh : ∀ p ∈ I₁ ×ˢ I₂, 0 ≤ chord u v a₁ a₂ p)
    (hi : ∀ p ∈ I₁ ×ˢ I₂, pitch u v a₁ a₂ p ∈ S)
    (k₁ k₂ : ℤ) (d : ℕ) (s t : ℝ) (z : (ZMod q)ˣ) :
    ‖line S (scaled (duetFreq u v a₁ a₂ I₁ I₂ d k₁ k₂) s) t (loc z)‖ ≤
      2*((1+|s|)*(1+|t|))^2*(peakAt d (-a₁) k₁ H (ZMod.unitsMap hn z) *
        peakAt d (-a₂) k₂ H (ZMod.unitsMap hm z)) := by
  let x := turn n d (-a₁) k₁ (rep (ZMod.unitsMap hn z))
  let y := turn m d (-a₂) k₂ (rep (ZMod.unitsMap hm z))
  have hf : Flat I₁ I₂ P (a₁*v) (a₂*u) := by
    intro i hi' j hj'
    have h' : (i,j) ∈ I₁ ×ˢ I₂ := mem_product.mpr ⟨hi',hj'⟩
    rw [← pitch_real (hh _ h')]
    exact ⟨((mem_box hp.le).mp (hs (hi _ h'))).1.le,((mem_box hp.le).mp (hs (hi _ h'))).2⟩
  let w (i : ℕ) := logPhase (s+t) i * phase (i*loc z)
  have hc : line S (scaled (duetFreq u v a₁ a₂ I₁ I₂ d k₁ k₂) s) t (loc z) =
      ∑ p ∈ I₁ ×ˢ I₂, logPhase (s+t) ((a₁:ℝ)*v*p.1+a₂*u*p.2)*phase (p.1*x+p.2*y) := by
    refine Eq.trans ?_ ((collect_sum hi (duet d k₁ k₂) w).trans ?_)
    · refine sum_congr rfl fun i _ => ?_
      unfold scaled duetFreq w
      rw [← phase_merge];ring
    refine sum_congr rfl fun p hp' => ?_
    unfold w x y
    rw [pitch_real (hh _ hp'),← pitch_phase he he' hn hm (hh _ hp') k₁ k₂ d z,
      pitch_real (hh _ hp')]
    ring
  have hr := zero_le_one.trans h.big
  rw [hc]
  exact (hf.grid hp hr h.left h.right (s+t) x y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (one_sum s t) 2) (by norm_num))
      (mul_nonneg (amp_nn hr x) (amp_nn hr y)))

end
end
end Collisions.Levels
