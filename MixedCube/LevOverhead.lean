module

public import MixedCube.LevDense
public import MixedCube.OpenInputs

/-! # Uniform constants for the spectral estimates -/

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

def ppm : ℝ := 1/1000000

theorem ppm_pos : 0 < ppm := by norm_num [ppm]

structure Budget (X : ℝ) : Prop extends Ambient X ppm where
  regular : Real.exp 301000+16*(2*Real.exp 301200*10^13) ≤ X^ppm
  exceptional : 16*100000*moment ≤ X^ppm
  arch : costConstant*toll ≤ X^ppm
  far : 4*Real.pi*(100*Real.exp 6) ≤ X^ppm

theorem budget_eventually : ∀ᶠ X : ℝ in atTop, Budget X := by
  have ht := tendsto_rpow_atTop ppm_pos
  filter_upwards [Progressions.ambient_eventually ppm_pos (by norm_num [ppm]),
    ht.eventually (eventually_ge_atTop (Real.exp 301000+16*(2*Real.exp 301200*10^13))),
    ht.eventually (eventually_ge_atTop (16*100000*moment)),
    ht.eventually (eventually_ge_atTop (costConstant*toll)),
    ht.eventually (eventually_ge_atTop (4*Real.pi*(100*Real.exp 6)))] with X hx h₁ h₂ h₃ h₄
  exact ⟨hx,h₁,h₂,h₃,h₄⟩

namespace Budget
variable (h : Budget X)
include h

theorem scope : Scope X (X^(2*ppm)) := by
  rw [two_mul,Real.rpow_add h.xp,← sq]
  exact scope_of h.toAmbient

theorem plus (h₁ : Cover X A t₁) (h₂ : Cover X B t₂)
    (hu : t₁+ppm ≤ t₃) (hv : t₂+ppm ≤ t₃) :
    Cover X (A+B) t₃ := by
  refine ⟨add_nonneg h₁.nn h₂.nn,?_⟩
  refine (add_le_add (h₁.weaken h.one (show t₁ ≤ t₃-ppm by linarith)).le
    (h₂.weaken h.one (show t₂ ≤ t₃-ppm by linarith)).le).trans ?_
  rw [← two_mul]
  exact (h.c2.mul (h.pow _) h.xp).weaken h.one (by linarith) |>.le

theorem root (ha : Cover X A t) : Cover X (Real.sqrt A) (t/2) := by
  rw [Real.sqrt_eq_rpow,div_eq_mul_one_div t]
  exact ha.real (by norm_num) h.xp

theorem log_cost (hy : 1 ≤ Y) (hu : Y ≤ X^8) : Cover X (1+Real.log (2*Y)) ppm := by
  have hl := Real.log_nonneg (show 1 ≤ 2*Y by linarith)
  have he : 2*Y ≤ (2*X)^8 := by
    refine le_trans (mul_le_mul_of_nonneg_left hu (by norm_num)) ?_
    rw [mul_pow];gcongr;norm_num
  have hh := Real.log_le_log (by linarith : 0 < 2*Y) he
  rw [Real.log_pow] at hh
  norm_num at hh
  exact ⟨by linarith,by linarith [h.logs.log]⟩

theorem fixed (hy : 1 ≤ Y) (hu : Y ≤ X^8) :
    Cover X (Real.exp 301000+16*regularCost Y) (2*ppm) := by
  have hh := h.log_cost hy hu
  have ha := Real.log_nonneg (show 1 ≤ 2*Y by linarith)
  have h₁ := (show Cover X (Real.exp 301000+16*(2*Real.exp 301200*10^13)) ppm from
    ⟨by positivity,h.regular⟩).mul hh h.xp
  rw [two_mul]
  unfold regularCost
  exact ⟨by positivity,le_trans (by linarith [mul_nonneg (Real.exp_pos 301000).le ha]) h₁.le⟩

end Budget

end
end
end Collisions.Levels
