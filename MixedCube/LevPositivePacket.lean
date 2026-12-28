module

public import MixedCube.LevFar

/-! # A uniform bound including arbitrarily small positive differences -/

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

theorem price_positive (hq : JRange X s l₀ Q j₀) (hd : DenRange X s d₁)
    (ht : Segment Q T) (hl : 0 < d) (hu : (d:ℝ) ≤ X^ppm)
    (minus : Bool) (k k₁ k₂ : ℤ) :
    ‖∑ p ∈ I₁ ×ˢ I₂ with 0 < chord u v a₁ a₂ p,
      duet d k₁ k₂ p * packet C n₁ n₂ minus T k d₁ u v a₁ a₂ p‖ ≤
      X^(2*s+z₀/2-395*ppm) := by
  have ha (p : ℕ × ℕ) := (duet_one d k₁ k₂ p).le
  by_cases hw : spanCost s l₀ z₀ ≤ -600*ppm ∨ s ≤ 558/1000
  · have he : spanCost s l₀ z₀ ≤ -600*ppm ∨ s ≤ 558/1000 ∨ False :=
      hw.imp_right Or.inl
    exact (h.price_set hq hd ht (filter_subset _ _) (fun _ hp => (mem_filter.mp hp).2)
      (fun p _ => ha p) (he.imp_right (fun h => h.imp_right False.elim)) minus k).trans
      (h.order (by linarith [ppm_pos]))
  push Not at hw
  obtain ⟨hb,hs⟩ := hw
  let F := step X s l₀ z₀
  let x := (a₁:ℝ)*v
  let y := (a₂:ℝ)*u
  let f (p : ℕ × ℕ) := duet d k₁ k₂ p * packet C n₁ n₂ minus T k d₁ u v a₁ a₂ p
  have he : (I₁ ×ˢ I₂).filter (fun p => 0 < chord u v a₁ a₂ p) =
      (I₁ ×ˢ I₂).filter (fun p => 0 < x*p.1+y*p.2) := by
    refine filter_congr fun p _ => ?_
    unfold x y
    rw [← chord_real]
    norm_cast
  have hh (p) (hp : p ∈ thin F x y I₁ I₂) : 0 < chord u v a₁ a₂ p := by
    have hc := (thin_range h.step_pos hp).1
    unfold x y at hc
    rw [← chord_real] at hc
    exact_mod_cast hc
  have hc := h.thin_cost (h.toRegime.dense hb hs).1
  have h₁ := h.price_set hq hd ht (filter_subset _ _) hh
    (fun p _ => ha p) (.inr (.inr hc)) minus k
  have h₂ : ‖∑ r ∈ keys F x y I₁ I₂, ∑ p ∈ patch F x y I₁ I₂ r, f p‖ ≤
      X^(4006*ppm+(2*s+z₀/2-9000*ppm)) :=
    sum_price h.xp h.grids (fun r hr => h.price_patch hq hd ht hb hs hl hu r
      (mem_filter.mp hr).2 minus k k₁ k₂)
  rw [he,patch_sum h.step_pos]
  exact ((norm_add_le ..).trans (add_le_add h₂ h₁)).trans
    (h.plus (h.pow _) (h.pow _) (by linarith [ppm_pos]) (by linarith [ppm_pos])).le

end Bench

end
end
end Collisions.Levels
