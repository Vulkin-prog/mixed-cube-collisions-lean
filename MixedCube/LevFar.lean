module

public import MixedCube.LevGridBill

/-! # A full spectral dyad for each rectangle away from the zero line -/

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

theorem price_patch (hq : JRange X s l₀ Q j₀) (hd : DenRange X s d₁)
    (ht : Segment Q T) (hb : -600*ppm < spanCost s l₀ z₀) (hs : 558/1000 < s)
    (hl : 0 < d) (hu : (d:ℝ) ≤ X^ppm)
    (r : ℤ × ℤ) (hr : far r) (minus : Bool) (k k₁ k₂ : ℤ) :
    ‖∑ p ∈ patch (step X s l₀ z₀) ((a₁:ℝ)*v) ((a₂:ℝ)*u) I₁ I₂ r,
      duet d k₁ k₂ p * packet C n₁ n₂ minus T k d₁ u v a₁ a₂ p‖ ≤
      X^(2*s+z₀/2-9000*ppm) := by
  let F := step X s l₀ z₀
  let x := (a₁:ℝ)*v
  let y := (a₂:ℝ)*u
  let S := patch F x y I₁ I₂ r
  let P := (r.1+r.2+2:ℝ)*F/2
  have hp : 0 < P := far_pos h.step_pos hr
  have ha (p) (hp : p ∈ S) : P < (chord u v a₁ a₂ p:ℝ) ∧ (chord u v a₁ a₂ p:ℝ) ≤ 2*P := by
    rw [chord_real];exact far_range h.step_pos hr hp
  have hn (p) (hp' : p ∈ S) : 0 < chord u v a₁ a₂ p := by exact_mod_cast hp.trans (ha _ hp').1
  have hx := h.xp
  rcases S.eq_empty_or_nonempty with h₀|⟨p,hp'⟩
  · rw [show patch _ _ _ I₁ I₂ r = ∅ from h₀,sum_empty,norm_zero];positivity
  have hl' : 1 ≤ 2*P := (show 1 ≤ (chord u v a₁ a₂ p:ℝ) by
    exact_mod_cast (show 1 ≤ chord u v a₁ a₂ p from hn _ hp')).trans (ha _ hp').2
  have ht' : PitchRange X s l₀ z₀ P := by
    refine ⟨?_,hp.le,(ha _ hp').1.le.trans ((le_abs_self _).trans
      (h.pitch_upper (mem_patch.mp hp').1))⟩
    rw [Real.rpow_neg hx.le,inv_le_iff_one_le_mul₀ (by positivity),mul_comm P]
    exact hl'.trans (mul_le_mul_of_nonneg_right h.two hp.le)
  have he (p) (hp' : p ∈ S) : pitch u v a₁ a₂ p ∈ box P := by
    apply (mem_box hp.le).mpr
    rw [← Int.cast_natCast,pitch_cast (hn _ hp').le]
    exact ha _ hp'
  exact (h.restrict (h.cross.left.cell_row h.step_pos x r.1)
    (h.cross.right.cell_row h.step_pos y r.2)).price_rectangle hq hd ht ht'
      (fun p hp => (hn p hp).le) he hb hs hl hu minus k k₁ k₂

end Bench

end
end
end Collisions.Levels
