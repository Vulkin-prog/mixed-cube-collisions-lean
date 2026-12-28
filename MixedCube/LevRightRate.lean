module

public import MixedCube.LevSurvey

/-! # The rational column at the useful height -/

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
theorem ppm_small : ppm ≤ 1/1000 := by norm_num [ppm]

namespace Survey
variable (h : Survey X s l₀ z₀ C n₁ n₂)
include h

theorem gt_den (hd : DenRange X s d) : d < n₁*n₂ := by
  have hh : X^(s-1/2+8*ppm) < X^(2*l₀-z₀) :=
    Real.rpow_lt_rpow_of_exponent_lt h.xp' (by linarith [h.stop,h.minlevel,ppm_small])
  exact_mod_cast (hd.2.le.trans_lt hh).trans_le h.lowN

theorem height_right (hd : DenRange X s d) : 1 ≤ secondHeight (n₁*n₂) d := by
  rw [secondHeight,one_le_div (Nat.cast_pos.mpr hd.1)]
  exact_mod_cast (h.gt_den hd).le

theorem right (hq : JRange X s l₀ Q j₀) (hs : Segment Q T)
    (hd : DenRange X s d) (k : ℤ) :
    Rate h.fullpos Q (secondHeight (n₁*n₂) d) T (fun i => conj (rational k d i))
      X (j₀+z₀/2+32*ppm) := by
  obtain ⟨rfl,_,hj⟩ := hq
  have hx := h.xp
  have hl := h.toBudget.right (ν:=2*l₀-z₀) (j₀:=j₀) (z₀:=z₀/2+16*ppm) h.fullpos (by positivity) hs hd.1 (h.gt_den hd)
    (h.height_right hd) (div_mul_cancel₀ _ (by have := hd.1; positivity)).le
  have hp := h.pow j₀
  have hu : (100000*(X^j₀*((n₁*n₂:ℕ):ℝ)))^2 ≤ X^20 := by
    have hh := ((h.fix (c:=100000) (by norm_num) (by norm_num)).mul
      (hp.mul (show Cover X ((n₁*n₂:ℕ):ℝ) 1 from
        ⟨by positivity,by simpa using h.upper⟩) hx) hx).nat 2 hx
    rw [← Real.rpow_natCast X 20]
    exact (hh.weaken (s:=((20:ℕ):ℝ)) h.one (by push_cast;linarith [h.junit,ppm_small])).le
  have he : secondHeight (n₁*n₂) d ≤ X^8 := by
    exact (div_le_self (by positivity) (show (1:ℝ) ≤ d by exact_mod_cast hd.1)).trans
      (h.upper.trans (le_self_pow₀ h.one (by decide)))
  exact (hl hu he hp h.lowN (show 0 ≤ z₀/2+16*ppm by linarith [h.gcd,ppm_pos])
    (by linarith [h.jmax]) k).mono h.one (by linarith)

end Survey

end
end
end Collisions.Levels
