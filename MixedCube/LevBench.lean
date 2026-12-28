module

public import MixedCube.LevBlockRate

/-! # A difference packet at the scales used for dispersion -/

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

structure Bench (X s l z C : ℝ) (n₁ n₂ u v : ℕ) (a b : ℤ)
    (I J : Finset ℕ) : Prop extends Survey X s l z C n₁ n₂ where
  cross : Crossing u v a b (X^pulse s) (X^ppm) I J
  left : Between X u (l-z) (l-z+ppm)
  rightSize : Between X v (l-z) (l-z+ppm)
  divides : u*v ∣ n₁

namespace Bench
variable (h : Bench X s l₀ z₀ C n₁ n₂ u v a₁ a₂ I₁ I₂)
include h

theorem restrict {I₁' I₂' : Finset ℕ} (hi : Row (X^pulse s) I₁') (hj : Row (X^pulse s) I₂') :
    Bench X s l₀ z₀ C n₁ n₂ u v a₁ a₂ I₁' I₂' :=
  ⟨h.toSurvey,⟨h.cross.up,h.cross.vp,h.cross.cop,hi,hj,h.cross.la,h.cross.rb,
    h.cross.ab,h.cross.bb,h.cross.big⟩,h.left,h.rightSize,h.divides⟩

theorem pitch_upper (hi : p₁ ∈ I₁ ×ˢ I₂) :
    |(chord u v a₁ a₂ p₁:ℝ)| ≤ X^(pHigh s l₀ z₀) := by
  obtain ⟨hi,hj⟩ := mem_product.mp hi
  have hx := h.xp
  have ha : Cover X |(a₁:ℝ)| ppm := ⟨by positivity,h.cross.ab⟩
  have hb : Cover X |(a₂:ℝ)| ppm := ⟨by positivity,h.cross.bb⟩
  have hi' : Cover X (p₁.1:ℝ) (pulse s) := ⟨by positivity,h.cross.left.high _ hi⟩
  have hj' : Cover X (p₁.2:ℝ) (pulse s) := ⟨by positivity,h.cross.right.high _ hj⟩
  unfold chord
  push_cast
  refine (abs_add_le ..).trans ?_
  simp only [abs_mul,Nat.abs_cast]
  exact (h.plus ((ha.mul hi' hx).mul h.rightSize.high hx)
    ((hb.mul hj' hx).mul h.left.high hx) (t₃:=pHigh s l₀ z₀)
    (by unfold pHigh;linarith [ppm_pos]) (by unfold pHigh;linarith [ppm_pos])).le

theorem density : Cover X (1+2*X^ppm*X^pulse s/u) (z₀/2+60*ppm) := by
  have hx := h.xp
  exact h.plus h.c1 (((h.c2.mul (h.pow ppm) hx).mul (h.pow (pulse s)) hx).div h.left.low hx)
    (by linarith [h.gcd,ppm_pos]) (by linarith [h.half,h.gcdHigh,ppm_pos])

theorem full_card {R : Finset (ℕ × ℕ)} (hs : R ⊆ I₁ ×ˢ I₂) :
    Cover X (R.card:ℝ) (2*pulse s) := by
  refine ⟨by positivity,(Nat.cast_le.mpr (card_le_card hs)).trans (h.cross.plain.trans_eq ?_)⟩
  rw [two_mul,Real.rpow_add h.xp,sq]

theorem mass {R : Finset (ℕ × ℕ)} (hr : Cover X (R.card:ℝ) (2*pulse s+Δ)) :
    Cover X ((1+2*X^ppm*X^pulse s/u)*R.card) (2*pulse s+z₀/2+60*ppm+Δ) :=
  (h.density.mul hr h.xp).weaken h.one (by linarith)

theorem base_rate (hp : PitchRange X s l₀ z₀ P) (hs : S ⊆ box P)
    (ht : S₂ ⊆ I₁ ×ˢ I₂) (hh : ∀ p ∈ S₂, 0 ≤ chord u v a₁ a₂ p)
    (ha : ∀ p ∈ S₂, ‖a₂' p‖ ≤ 1) (hm : ∀ p ∈ S₂, pitch u v a₁ a₂ p ∈ S)
    (hc : Cover X (S₂.card:ℝ) (2*pulse s+Δ)) :
    Rate h.fullpos P (firstHeight X P 0 n₁) S (collect S₂ (pitch u v a₁ a₂) a₂') X
      (2*pulse s+z₀/2+64*ppm+Δ) := by
  have he := h.payout (Between.pos hp h.xp) 0
  rw [Real.rpow_zero,mul_one] at he
  exact (h.toBudget.basic h.fullpos (Between.pos hp h.xp) (h.height_aux hp le_rfl)
    (h.height_top hp (by norm_num)) hs (h.cross.energy ht hh ha hm)
    (he.trans_le (Nat.cast_le.mpr h.lift)) (h.mass hc)).mono h.one (by linarith)

end Bench

end
end
end Collisions.Levels
