module

public import MixedCube.LevPeakProduct
public import MixedCube.LevSparse

/-! # A spectral column on a full rectangle of differences -/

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

theorem Crossing.dense_raw [NeZero q] (hx : Scope X Z)
    (hp : 0 < P) (hs : S ⊆ box P)
    (hh : ∀ p ∈ I₁ ×ˢ I₂, 0 ≤ chord u v a₁ a₂ p)
    (hi : ∀ p ∈ I₁ ×ˢ I₂, pitch u v a₁ a₂ p ∈ S)
    (hd : 0 < d) (hu : d*A < u) (hv : d*A < v)
    (hdq : u*v ∣ q) (hl : (q:ℝ) ≤ U*u) (hr : (q:ℝ) ≤ U*v)
    (hX : (U*d)^2 ≤ X^20) (k₁ k₂ : ℤ) (s t : ℝ) :
    ‖rawSquare q S (scaled (duetFreq u v a₁ a₂ I₁ I₂ d k₁ k₂) s) t‖ ≤
      gridBill Z A H U d*(1+|s|)^4*(1+|t|)^4 := by
  obtain ⟨r,er⟩ := hdq
  have he : q = u*r*v := by rw [er,mul_right_comm]
  have he' : q = v*r*u := by rw [er]; ring
  have hu' := h.up
  have hv' := h.vp
  have hr' := Nat.pos_of_mul_pos_left (show 0 < u*v*r from er ▸ NeZero.pos q)
  have hn : u*r ∣ q := by rw [he];exact dvd_mul_right ..
  have hm : v*r ∣ q := by rw [he'];exact dvd_mul_right ..
  have : NeZero (u*r) := ⟨by positivity⟩
  have : NeZero (v*r) := ⟨by positivity⟩
  have hs' : Nat.lcm (u*r) (v*r) = q := by rw [Nat.lcm_mul_right,h.cop.lcm_eq_mul,← er]
  have hb := zero_le_one.trans h.big
  have hn₁ : ((u*r:ℕ):ℝ) ≤ U := by
    rw [he,Nat.cast_mul] at hr;exact le_of_mul_le_mul_right hr (by positivity)
  have hn₂ : ((v*r:ℕ):ℝ) ≤ U := by
    rw [he',Nat.cast_mul] at hl;exact le_of_mul_le_mul_right hl (by positivity)
  have hc := single_peaks hx hb hd h.la h.ab
    (hu.trans_le (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ hr'))) hn₁ hX k₁
  have hc' := single_peaks hx hb hd h.rb h.bb
    (hv.trans_le (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ hr'))) hn₂ hX k₂
  have ht := mul_le_mul hc hc' (sum_nonneg fun _ _ => both_nn hb _)
    ((sum_nonneg fun _ _ => both_nn hb _).trans hc)
  have hg := (reduce_sum hn hm hs' (fun _ => both_nn hb _) (fun _ => both_nn hb _)).trans ht
  refine (h.product_bound he he' hn hm hp hs hh hi k₁ k₂ d s t).trans
    ((mul_le_mul_of_nonneg_left hg (sq_nonneg _)).trans_eq ?_)
  unfold gridBill;ring

theorem Crossing.dense (hx : Scope X Z) (hN : 0 < N) (hp : 0 < P) (hy : 1 ≤ Y)
    (hs : S ⊆ box P) (hh : ∀ p ∈ I₁ ×ˢ I₂, 0 ≤ chord u v a₁ a₂ p)
    (hi : ∀ p ∈ I₁ ×ˢ I₂, pitch u v a₁ a₂ p ∈ S)
    (hd : 0 < d) (hu : d*A < u) (hv : d*A < v)
    (hdN : u*v ∣ N) (hl : 100000*(P*Y) ≤ U*u) (hr : 100000*(P*Y) ≤ U*v)
    (hX : (U*d)^2 ≤ X^20) (k₁ k₂ : ℤ) :
    Priced hN P Y S (duetFreq u v a₁ a₂ I₁ I₂ d k₁ k₂)
      (envelope N P Y ((1+2*A*H/u)*(I₁ ×ˢ I₂).card) (gridBill Z A H U d)) := by
  refine priced hN hp hy hs (h.energy (Subset.refl _) hh
    (fun p _ => (duet_one d k₁ k₂ p).le) hi) (by unfold gridBill; positivity) ?_
  intro c hc
  have he := modulus_high hN hc
  exact h.dense_raw (q:=((positive hN*c:ℕ+):ℕ)) hx hp hs hh hi hd hu hv (hdN.trans (dvd_mul_right N _))
    (he.trans hl) (he.trans hr) hX k₁ k₂

end
end
end Collisions.Levels
