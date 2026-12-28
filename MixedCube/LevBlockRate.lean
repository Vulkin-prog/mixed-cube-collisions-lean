module

public import MixedCube.LevPenalty

/-! # The price of an arbitrary left column paired with a rational right column -/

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
namespace Survey
variable (h : Survey X s l₀ z₀ C n₁ n₂)
include h

theorem combined (ha : Arch n₁ C P Q Y) (hy : Y ≤ X^8)
    (hq : JRange X s l₀ Q j₀) (hd : DenRange X s d) (hg : γ ≤ 75/1000)
    (hl : Cover X A (2*pulse s+z₀+Δ)) (hr : Cover X E (j₀+z₀/2+32*ppm)) :
    Cover X (Real.sqrt n₁ * C *
      (totalCost Y (firstHeight X P γ n₁) (secondHeight (n₁*n₂) d) A E*toll))
      (2*s+z₀/2+(s+3*l₀/4-3/4)+100*ppm+Δ/2-γ/4) := by
  have hx := h.xp
  have he := h.penalty_rate ha hq hd hg
  have hc := (h.root h.level.high).mul h.modulus.high hx
  have hb : Cover X (costConstant*toll) ppm := ⟨mul_nonneg cost_nn toll_nn,h.arch⟩
  have ht := hb.mul (h.log_cost ha.one hy) hx
  have hh := hc.mul (((ht.mul he hx).mul (h.root hl) hx).mul (h.root hr) hx) hx
  have hj := hq.2.2
  unfold jHigh at hj
  unfold totalCost
  convert hh.weaken h.one
    (s:=2*s+z₀/2+(s+3*l₀/4-3/4)+100*ppm+Δ/2-γ/4)
    (by unfold pulse;linarith [ppm_pos]) using 2
  ring

theorem block_rate (hp : PitchRange X s l₀ z₀ P) (hq : JRange X s l₀ Q j₀)
    (hd : DenRange X s d) (hg : γ ≤ 75/1000) (hs : S ⊆ box P)
    (ht : Segment Q T)
    (hl : Rate h.fullpos P (firstHeight X P γ n₁) S (fun i => polar minus (α i))
      X (2*pulse s+z₀+Δ)) (k : ℤ) :
    ‖block C n₁ n₂ minus S T α (rational k d)‖ ≤
      X^(2*s+z₀/2+(s+3*l₀/4-3/4)+100*ppm+Δ/2-γ/4) := by
  obtain ⟨A,hA,hA'⟩ := hl
  obtain ⟨E,hE,hE'⟩ := h.right hq ht hd k
  obtain ⟨Y,ha,hy⟩ := h.make_arch hp hq
  exact (ha.mixed h.extra h.gt h.cop hs ht.sub hA hE).trans
    (h.combined ha hy hq hd hg hA' hE').le

end Survey

end
end
end Collisions.Levels
