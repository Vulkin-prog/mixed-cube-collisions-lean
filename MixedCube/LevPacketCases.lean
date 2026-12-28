module

public import MixedCube.LevPacketRate

/-! # Reassembly of the positive difference frequencies -/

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

theorem price_set (hq : JRange X s l₀ Q j₀) (hd : DenRange X s d₁) (ht : Segment Q T)
    (hs : S₂ ⊆ I₁ ×ˢ I₂) (hh : ∀ p ∈ S₂, 0 < chord u v a₁ a₂ p)
    (ha : ∀ p ∈ S₂, ‖a₂' p‖ ≤ 1)
    (he : spanCost s l₀ z₀ ≤ -600*ppm ∨ s ≤ 558/1000 ∨
      Cover X (S₂.card:ℝ) (2*pulse s-1500*ppm))
    (minus : Bool) (k : ℤ) :
    ‖∑ p ∈ S₂, a₂' p * packet C n₁ n₂ minus T k d₁ u v a₁ a₂ p‖ ≤
      X^(2*s+z₀/2-398*ppm) := by
  have hx := h.xp
  have hc (p) (hp : p ∈ S₂) : 0 < pitch u v a₁ a₂ p ∧
      (pitch u v a₁ a₂ p:ℝ) ≤ X^(pHigh s l₀ z₀) := by
    refine ⟨by unfold pitch;have := hh _ hp;omega,?_⟩
    rw [← Int.cast_natCast,pitch_cast (hh _ hp).le]
    exact (le_abs_self _).trans (h.pitch_upper (hs hp))
  have hl := h.punit
  have hu : X^(pHigh s l₀ z₀) ≤ X^20 :=
    (h.order hl).trans ((Real.rpow_one X).le.trans (le_self_pow₀ h.one (by decide)))
  rw [show 2*s+z₀/2-398*ppm = 2*ppm+(2*s+z₀/2-400*ppm) by ring]
  refine sum_dyads h.toAmbient (by positivity) hu hc ?_
  intro P hp hp'
  exact h.price_dyad (P:=P) ⟨hp,by have := (Real.rpow_pos_of_pos hx (-ppm)).trans_le hp;positivity,
    hp'⟩ hq hd ht ((filter_subset _ _).trans hs) (fun _ hp => (hh _ (mem_filter.mp hp).1).le)
    (fun _ hp => ha _ (mem_filter.mp hp).1) (fun _ hp => (mem_filter.mp hp).2)
    (he.imp_right fun h => h.imp_right fun he =>
      ⟨by positivity,(Nat.cast_le.mpr (card_filter_le ..)).trans he.le⟩) minus k

theorem price_rectangle (hq : JRange X s l₀ Q j₀) (hd : DenRange X s d₁)
    (ht : Segment Q T) (hp : PitchRange X s l₀ z₀ P) (hh : ∀ p ∈ I₁ ×ˢ I₂, 0 ≤ chord u v a₁ a₂ p)
    (hm : ∀ p ∈ I₁ ×ˢ I₂, pitch u v a₁ a₂ p ∈ box P)
    (hb : -600*ppm < spanCost s l₀ z₀) (hs : 558/1000 < s)
    (hl : 0 < d) (hu : (d:ℝ) ≤ X^ppm)
    (minus : Bool) (k k₁ k₂ : ℤ) :
    ‖∑ p ∈ I₁ ×ˢ I₂, duet d k₁ k₂ p * packet C n₁ n₂ minus T k d₁ u v a₁ a₂ p‖ ≤
      X^(2*s+z₀/2-9000*ppm) := by
  rw [packet_eq hm]
  obtain ⟨ha,hz,hc⟩ := h.toRegime.dense hb hs
  obtain ⟨r,t,he⟩ := polar_duet u v a₁ a₂ I₁ I₂ d k₁ k₂ minus
  have hr := h.left_dense hp (Subset.refl _) hh hm ha hz hl hu r t
  rw [← he] at hr
  refine (h.block_rate hp hq hd (by norm_num) (Subset.refl _) ht hr k).trans (h.order ?_)
  norm_num [ppm];linarith

end Bench

end
end
end Collisions.Levels
