module

public import MixedCube.LevLeftRates

/-! # A gain of four hundredths in the first height on dense rectangles -/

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

open Complements.Central (Cover)
open Progressions (Ambient Between SplitSize)
variable {s₁ s₂ t₁ t₂ t₃ γ θ₀ ξ₀ h₀ l₀ z₀ j₀ σ δ₀ ρ ν Y₀ N₁ P₀ Q₀ L₀ M₀ : ℝ}
    {n₁ n₂ d₁ d₂ u₁ u₂ r₁ c₁ g₀ : ℕ}
variable {z₁ Δ κ₀ : ℝ} {a₅ b₁ b₂ : ℤ}
namespace Bench
variable (h : Bench X s l₀ z₀ C n₁ n₂ u v a₁ a₂ I₁ I₂)
include h

theorem left_dense (hp : PitchRange X s l₀ z₀ P) (hs : S ⊆ box P)
    (hh : ∀ p ∈ I₁ ×ˢ I₂, 0 ≤ chord u v a₁ a₂ p)
    (hm : ∀ p ∈ I₁ ×ˢ I₂, pitch u v a₁ a₂ p ∈ S)
    (hb : 9/100 ≤ pulse s) (hz : z₀ ≤ 3/1000)
    (hd : 0 < d) (hd' : (d:ℝ) ≤ X^ppm) (k₁ k₂ : ℤ) :
    Rate h.fullpos P (firstHeight X P (4/100) n₁) S (duetFreq u v a₁ a₂ I₁ I₂ d k₁ k₂)
      X (2*pulse s+z₀+68*ppm) := by
  have hx := h.xp
  have hc := Between.pos hp hx
  let γ : ℝ := 4/100
  let b := l₀+8*ppm+γ
  have hB := h.pow b
  have hH := h.pow (pulse s)
  have hD : Cover X d ppm := ⟨by positivity,hd'⟩
  have hu : d*X^ppm < X^(l₀-z₀) :=
    ((hD.mul (h.pow ppm) hx).le.trans_lt
      (Real.rpow_lt_rpow_of_exponent_lt h.xp' (by linarith [h.low,ppm_small])))
  have he : Cover X (gridBill (X^(2*ppm)) (X^ppm) (X^pulse s) (X^b) d)
      (2*l₀+2*pulse s) := by
    have hh := h.plus (hH.nat 2 hx) (hB.mul hD hx) (t₃:=b+2*ppm)
      (by unfold b γ;push_cast;linarith [h.half,show ppm ≤ 1/100000 by norm_num [ppm]])
      (by linarith)
    have ht := (h.fix (c:=16) (by norm_num) (by norm_num)).mul ((h.pow (2*ppm)).nat 2 hx) hx
    have hs := ((ht.mul (h.pow ppm) hx).mul hh hx).nat 2 hx
    exact ((h.fix (c:=4) (by norm_num) (by norm_num)).mul hs hx).weaken h.one
      (by unfold b γ;push_cast;linarith [ppm_small])
  have hg (a : ℕ) (hl : X^(l₀-z₀) ≤ a) : 100000*(P*firstHeight X P γ n₁) ≤ X^b*a := by
    refine (h.payout_max hc γ).trans ?_
    rw [show 2*l₀-z₀+8*ppm+γ = b+(l₀-z₀) by unfold b;ring,Real.rpow_add hx]
    gcongr
  have hU : (X^b*d)^2 ≤ X^20 := by
    rw [← Real.rpow_natCast X 20]
    exact ((hB.mul hD hx).nat 2 hx).weaken h.one
      (s:=((20:ℕ):ℝ)) (by unfold b γ;push_cast;linarith [h.width,ppm_small]) |>.le
  exact h.price_from hp (by norm_num) (by norm_num) (Subset.refl _) he
    (h.cross.dense h.scope h.fullpos hc (h.height_aux hp (by norm_num)) hs hh hm hd
      (hu.trans_le h.left.low) (hu.trans_le h.rightSize.low)
      (h.divides.trans (dvd_mul_right ..)) (hg _ h.left.low) (hg _ h.rightSize.low)
      hU k₁ k₂)

end Bench

end
end
end Collisions.Levels
