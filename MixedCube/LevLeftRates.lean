module

public import MixedCube.LevBench

/-! # Sufficient arithmetic estimates for a gain in the first height -/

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

theorem price_from (hp : PitchRange X s l₀ z₀ P) (hg : 0 ≤ γ) (hg' : γ ≤ 75/1000)
    (ht : S₂ ⊆ I₁ ×ˢ I₂)
    (he : Cover X E (2*l₀+2*pulse s))
    (hr : Priced h.fullpos P (firstHeight X P γ n₁) S α
      (envelope (n₁*n₂) P (firstHeight X P γ n₁)
        ((1+2*X^ppm*X^pulse s/u)*S₂.card) E)) :
    Rate h.fullpos P (firstHeight X P γ n₁) S α X (2*pulse s+z₀+68*ppm) := by
  have hc := (h.density.mul (h.full_card ht) h.xp)
  have hi : Cover X (1+P/((n₁*n₂:ℕ):ℝ)) ppm :=
    h.plus h.c1 ((Between.high hp).div h.lowN h.xp)
      (by linarith) (by linarith [h.pmax,ppm_pos])
  exact ⟨_,hr,h.charge (h.height_aux hp hg) (h.height_top hp hg') h.lowN hi hc he
    (by linarith [h.gcd,ppm_pos]) (by linarith [ppm_pos])⟩

theorem payout_max (hp : 0 < P) (γ : ℝ) :
    100000*(P*firstHeight X P γ n₁) ≤ X^(2*l₀-z₀+8*ppm+γ) :=
  (h.payout hp γ).le.trans (h.level.high.mul (h.pow γ) h.xp).le

theorem left_sparse (hp : PitchRange X s l₀ z₀ P) (hs : S ⊆ box P)
    (ht : S₂ ⊆ I₁ ×ˢ I₂) (hh : ∀ p ∈ S₂, 0 ≤ chord u v a₁ a₂ p)
    (ha : ∀ p ∈ S₂, ‖a₂' p‖ ≤ 1) (hm : ∀ p ∈ S₂, pitch u v a₁ a₂ p ∈ S)
    (hb : 3*pulse s+75/1000+100*ppm ≤ l₀) :
    Rate h.fullpos P (firstHeight X P (75/1000) n₁) S (collect S₂ (pitch u v a₁ a₂) a₂') X
      (2*pulse s+z₀+68*ppm) := by
  have hx := h.xp
  have hc := Between.pos hp hx
  let γ : ℝ := 75/1000
  let b := 2*l₀-z₀+8*ppm+γ
  let f := z₀+8*ppm+γ
  have hB := h.pow b
  have hF := h.pow f
  have hH := h.pow (pulse s)
  have he : Cover X (rareBill (X^(2*ppm)) (X^b) (X^ppm) (X^pulse s) (X^f))
      (2*l₀+2*pulse s) := by
    have hu := h.root ((((h.pow ppm).mul hH hx).nat 2 hx).mul hF hx)
    exact ((((h.pow (2*ppm)).mul (h.root hB) hx).mul hu hx).mul ((hH.nat 2 hx).nat 2 hx)
      hx).weaken h.one (by unfold f b γ;push_cast;linarith [ppm_pos])
  have hf : X^b ≤ u*v*X^f := by
    have hh := ((h.left.mul h.rightSize hx).mul (Between.id hx f) hx).low
    exact h.toAmbient.low hh (by unfold b f;linarith)
  have hu : X^b ≤ X^20 := by
    rw [← Real.rpow_natCast X 20]
    exact h.order (by unfold b γ;push_cast;linarith [h.width,h.gcd,ppm_small])
  exact h.price_from hp (by norm_num) le_rfl ht he
    (h.cross.sparse h.scope h.fullpos hc (h.height_aux hp (by norm_num)) ht hh ha hm hs
      (h.divides.trans (dvd_mul_right ..)) (h.payout_max hc _) hf hu)

end Bench

end
end
end Collisions.Levels
