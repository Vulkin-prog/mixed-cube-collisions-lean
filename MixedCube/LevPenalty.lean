module

public import MixedCube.LevSelectArch

/-! # Cancellation of the left frequency in the height penalty -/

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

theorem ratio (ha : Arch n₁ C P Q Y) (hd : DenRange X s d) (γ : ℝ) :
    Y^2/(firstHeight X P γ n₁*secondHeight (n₁*n₂) d) ≤
      1000000*C^2*d/((n₁*n₂:ℕ):ℝ)/X^γ/Q := by
  have hx := h.xp
  have hn := h.npos
  have hn' := h.fullpos
  have hp := ha.pp
  have hq := ha.qp
  have he := hd.1
  unfold firstHeight secondHeight
  field_simp
  nlinarith only [arch_size ha]

theorem penalty_rate (ha : Arch n₁ C P Q Y) (hq : JRange X s l₀ Q j₀)
    (hd : DenRange X s d) (hg : γ ≤ 75/1000) :
    Cover X (penalty Y (firstHeight X P γ n₁) (secondHeight (n₁*n₂) d))
      ((3*s-1/2-(2*l₀-z₀)-γ-j₀+17*ppm)/4) := by
  obtain ⟨rfl,_,hj⟩ := hq
  have hx := h.xp
  have ht := h.fix (c:=1000000) (by norm_num) (by norm_num)
  have hc := (ht.mul (h.modulus.high.nat 2 hx) hx).mul hd.2 hx
  have he := ((hc.div h.lowN hx).div (le_refl (X^γ)) hx).div (le_refl (X^j₀)) hx
  let t := 3*s-1/2-(2*l₀-z₀)-γ-j₀+17*ppm
  have hp : 0 ≤ t := by
    unfold t
    unfold jHigh at hj
    linarith [h.high,h.start,h.gcd,ppm_pos]
  have hw : Cover X (max 1 (Y^2/(firstHeight X P γ n₁ * secondHeight (n₁*n₂) d))) t := by
    refine ⟨zero_le_one.trans (le_max_left ..),
      max_le (Real.one_le_rpow h.one hp) ((h.ratio ha hd γ).trans ?_)⟩
    exact (he.weaken h.one (by unfold t;push_cast;linarith)).le
  rw [div_eq_mul_one_div]
  exact hw.real (by norm_num) hx

end Survey

end
end
end Collisions.Levels
