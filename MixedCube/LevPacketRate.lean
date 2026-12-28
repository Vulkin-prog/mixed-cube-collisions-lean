module

public import MixedCube.LevPacket

/-! # A saving on each ordinary, sparse or thin frequency dyad -/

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

theorem price_dyad (hp : PitchRange X s l₀ z₀ P) (hq : JRange X s l₀ Q j₀)
    (hd : DenRange X s d₁) (ht : Segment Q T)
    (hs : S₂ ⊆ I₁ ×ˢ I₂) (hh : ∀ p ∈ S₂, 0 ≤ chord u v a₁ a₂ p)
    (ha : ∀ p ∈ S₂, ‖a₂' p‖ ≤ 1) (hm : ∀ p ∈ S₂, pitch u v a₁ a₂ p ∈ box P)
    (he : spanCost s l₀ z₀ ≤ -600*ppm ∨ s ≤ 558/1000 ∨
      Cover X (S₂.card:ℝ) (2*pulse s-1500*ppm))
    (minus : Bool) (k : ℤ) :
    ‖∑ p ∈ S₂, a₂' p * packet C n₁ n₂ minus T k d₁ u v a₁ a₂ p‖ ≤
      X^(2*s+z₀/2-400*ppm) := by
  rw [packet_eq hm]
  let a := fun p => polar minus (a₂' p)
  let α := collect S₂ (pitch u v a₁ a₂) a₂'
  have hu (p) (hp : p ∈ S₂) : ‖a p‖ ≤ 1 := by unfold a;rw [polar_norm];exact ha p hp
  have hb (Δ : ℝ) (hc : Cover X (S₂.card:ℝ) (2*pulse s+Δ))
      (hs' : spanCost s l₀ z₀+Δ/2 ≤ -600*ppm) :
      ‖block C n₁ n₂ minus (box P) T α (rational k d₁)‖ ≤ X^(2*s+z₀/2-400*ppm) := by
    have hr : Rate h.fullpos P (firstHeight X P 0 n₁) (box P)
        (fun i => polar minus (α i)) X (2*pulse s+z₀+(64*ppm+Δ-z₀/2)) := by
      unfold α
      rw [polar_collect]
      exact (h.base_rate hp (Subset.refl _) hs hh hu hm hc).mono h.one (by linarith)
    refine (h.block_rate hp hq hd (by norm_num) (Subset.refl _) ht hr k).trans (h.order ?_)
    unfold spanCost at hs';linarith [ppm_pos]
  by_cases hw : spanCost s l₀ z₀ ≤ -600*ppm
  · exact hb 0 (by rw [add_zero];exact h.full_card hs) (by linarith)
  have hw' := lt_of_not_ge hw
  by_cases ho : s ≤ 558/1000
  · obtain ⟨hl,hr⟩ := h.toRegime.sparse hw' ho
    have ht' : Rate h.fullpos P (firstHeight X P (75/1000) n₁) (box P)
        (fun i => polar minus (α i)) X (2*pulse s+z₀+68*ppm) := by
      unfold α
      rw [polar_collect]
      exact h.left_sparse hp (Subset.refl _) hs hh hu hm hl
    refine (h.block_rate hp hq hd le_rfl (Subset.refl _) ht ht' k).trans (h.order ?_)
    norm_num [ppm];linarith
  have hc := (he.resolve_left hw).resolve_left ho
  have hr := (h.toRegime.dense hw' (lt_of_not_ge ho)).2.2
  exact hb (-(1500*ppm)) (by rw [← sub_eq_add_neg];exact hc) (by
    unfold spanCost;linarith [h.gcd,ppm_pos])

end Bench

end
end
end Collisions.Levels
