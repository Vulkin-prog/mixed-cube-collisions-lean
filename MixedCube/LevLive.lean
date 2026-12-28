module

public import MixedCube.LevPositivePacket

/-! # Rejoining both signs without restoring the zero difference -/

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

theorem negated : Bench X s l₀ z₀ C n₁ n₂ u v (-a₁) (-a₂) I₁ I₂ :=
  ⟨h.toSurvey,⟨h.cross.up,h.cross.vp,h.cross.cop,h.cross.left,h.cross.right,
    neg_ne_zero.mpr h.cross.la,neg_ne_zero.mpr h.cross.rb,by simpa using h.cross.ab,
    by simpa using h.cross.bb,h.cross.big⟩,h.left,h.rightSize,h.divides⟩

theorem price_live (hq : JRange X s l₀ Q j₀) (hd : DenRange X s d₁)
    (ht : Segment Q T) (hl : 0 < d) (hu : (d:ℝ) ≤ X^ppm)
    (k k₁ k₂ : ℤ) :
    ‖∑ p ∈ I₁ ×ˢ I₂ with chord u v a₁ a₂ p ≠ 0, duet d k₁ k₂ p *
      ∑ j ∈ T, rational k d₁ j * kernel C n₁ n₂ (chord u v a₁ a₂ p) j‖ ≤
      X^(2*s+z₀/2-394*ppm) := by
  let S := (I₁ ×ˢ I₂).filter fun p => chord u v a₁ a₂ p ≠ 0
  let f (p : ℕ × ℕ) := duet d k₁ k₂ p *
    ∑ j ∈ T, rational k d₁ j * kernel C n₁ n₂ (chord u v a₁ a₂ p) j
  let P (p : ℕ × ℕ) := 0 < chord u v a₁ a₂ p
  have he (p) : chord u v (-a₁) (-a₂) p = -chord u v a₁ a₂ p := by unfold chord;ring
  have h₁ : ‖∑ p ∈ S with P p, f p‖ ≤ X^(2*s+z₀/2-395*ppm) := by
    refine le_trans (le_of_eq (congrArg norm ?_)) (h.price_positive hq hd ht hl hu false k k₁ k₂)
    refine sum_congr ?_ ?_
    · ext p
      simp only [S,P,mem_filter,and_assoc]
      apply and_congr_right;intro;omega
    intro p hp
    have hh := (mem_filter.mp hp).2
    have hp' : 0 < chord u v a₁ a₂ p := hh
    simp only [f,packet,freq,Bool.false_eq_true,↓reduceIte,pitch_cast hp'.le]
  have h₂ : ‖∑ p ∈ S with ¬P p, f p‖ ≤ X^(2*s+z₀/2-395*ppm) := by
    refine le_trans (le_of_eq (congrArg norm ?_))
      (h.negated.price_positive hq hd ht hl hu true k k₁ k₂)
    refine sum_congr ?_ ?_
    · ext p
      simp only [S,P,mem_filter,he,and_assoc]
      apply and_congr_right;intro;omega
    intro p hp
    have hh : 0 < chord u v (-a₁) (-a₂) p := by
      exact (mem_filter.mp hp).2
    simp only [f,packet,freq,↓reduceIte,pitch_cast hh.le,he,neg_neg]
  rw [← sum_filter_add_sum_filter_not S P f]
  exact ((norm_add_le ..).trans (add_le_add h₁ h₂)).trans
    (h.plus (h.pow _) (h.pow _) (by linarith) (by linarith)).le

end Bench

end
end
end Collisions.Levels
