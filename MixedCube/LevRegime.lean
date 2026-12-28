module

public import MixedCube.LevColumnRate

/-! # The exponents for both rows and both levels -/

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

def pulse (s : ℝ) := s-1/2+55*ppm
def jHigh (s l : ℝ) := l+s-1/2+15*ppm
def pHigh (s l z : ℝ) := pulse s+l-z+6*ppm
def spanCost (s l z : ℝ) := s+3*l/4-3/4-z/4

structure Regime (s l z : ℝ) : Prop where
  start : 1/2 ≤ s
  stop : s ≤ 6/10
  low : 165/1000 ≤ l
  high : 2*l ≤ s
  partner : 2*s-1 ≤ l
  shape : s ≤ 558/1000 ∨ s+2*l ≤ 1
  gcd : 0 ≤ z
  gcdHigh : z ≤ l+ppm

theorem regime (hs : SplitSize s₁ s₂) (hz : 0 ≤ z₀) (hl : z₀ ≤ s₂+ppm) :
    Regime (s₁+s₂) s₂ z₀ :=
  ⟨hs.long,hs.upper,hs.short,by linarith [hs.order],by linarith [hs.partner],hs.shape,hz,hl⟩

namespace Regime
variable (h : Regime s l₀ z₀)
include h

theorem gap : pulse s+100*ppm ≤ l₀ := by
  unfold pulse
  norm_num [ppm]
  linarith [h.stop,h.low]

theorem width : l₀ ≤ 3/10 := by linarith [h.high,h.stop]
theorem pulse_small : pulse s ≤ 101/1000 := by
  unfold pulse;norm_num [ppm];linarith [h.stop]
theorem pulse_pos : 0 < pulse s := by unfold pulse;linarith [ppm_pos,h.start]
theorem half : pulse s ≤ l₀/2+55*ppm := by unfold pulse;linarith [h.partner]
theorem pmax : pHigh s l₀ z₀ ≤ 2*l₀-z₀-90*ppm := by
  unfold pHigh;linarith [h.gap,ppm_pos]
theorem punit : pHigh s l₀ z₀ ≤ 1 := by
  unfold pHigh;linarith [h.pulse_small,h.width,h.gcd,show ppm ≤ 1/1000 by norm_num [ppm]]
theorem jmax : jHigh s l₀-(2*l₀-z₀) ≤ z₀/2+16*ppm := by
  unfold jHigh;linarith [h.partner,h.gcdHigh,ppm_pos]
theorem junit : jHigh s l₀ ≤ 1 := by
  unfold jHigh;linarith [h.stop,h.width,show ppm ≤ 1/1000 by norm_num [ppm]]
theorem minlevel : 16/100 ≤ 2*l₀-z₀ := by
  linarith [h.low,h.gcdHigh,show ppm ≤ 1/1000 by norm_num [ppm]]

theorem sparse (hb : -600*ppm < spanCost s l₀ z₀) (hs : s ≤ 558/1000) :
    3*pulse s + 75/1000 + 100*ppm ≤ l₀ ∧ s+3*l₀/4 ≤ 768/1000 := by
  unfold pulse
  unfold spanCost at hb
  norm_num [ppm] at hb ⊢
  constructor <;> linarith [h.gcd,h.high]

theorem dense (hb : -600*ppm < spanCost s l₀ z₀) (hs : 558/1000 < s) :
    9/100 ≤ pulse s ∧ z₀ ≤ 3/1000 ∧ s+3*l₀/4 ≤ 3/4 := by
  have he := h.shape.resolve_left (by linarith)
  unfold pulse
  unfold spanCost at hb
  norm_num [ppm] at hb ⊢
  constructor
  · linarith [h.gcd]
  constructor <;> linarith [h.stop]

end Regime

end
end
end Collisions.Levels
