module

public import MixedCube.LevRightRate

/-! # Choosing the spectral scale from the two frequency intervals -/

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

theorem make_arch (hp : PitchRange X s l₀ z₀ P) (hq : JRange X s l₀ Q j₀) :
    ∃ Y, Arch n₁ C P Q Y ∧ Y ≤ X^8 := by
  obtain ⟨rfl,hj,hj'⟩ := hq
  have hx := h.xp
  have hn := h.npos
  have hc := h.modpos
  have hp' := Between.pos hp hx
  have hπ : 1 ≤ 4*Real.pi := by linarith [Real.pi_gt_three]
  have hq' := h.pow j₀
  let R := Real.sqrt (P*X^j₀)
  have hr : 0 < R := by unfold R;positivity
  have hh : Cover X (4*Real.pi*(100*Real.exp 6)*R) (s-4*ppm) := by
    have hu := h.root ((Between.high hp).mul hq' hx)
    have ht : Cover X (4*Real.pi*(100*Real.exp 6)) ppm := ⟨by positivity,h.far⟩
    refine (ht.mul hu hx).weaken h.one ?_
    unfold pHigh
    unfold jHigh at hj'
    linarith [h.pulse_small,h.width,h.gcd,h.start,ppm_small]
  have hsl : 1 ≤ Real.sqrt n₁ := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  refine ⟨Real.sqrt n₁ * C / (4*Real.pi*R),⟨hn,hc,hp',by positivity,?_,?_⟩,?_⟩
  · rw [le_div_iff₀ (by positivity),← mul_assoc,mul_comm (100*_)]
    exact (hh.le.trans h.modulus.low).trans (le_mul_of_one_le_left hc.le hsl)
  · change 4*Real.pi * _ * R = _
    field_simp
  have hl : X^(-ppm) ≤ 4*Real.pi*R := by
    refine le_trans ?_ (le_mul_of_one_le_left hr.le hπ)
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_mul (Between.low hp) (h.order hj) (by positivity) hp'.le
  have hu := ((h.root h.topN).mul h.modulus.high hx).div hl hx
  rw [← Real.rpow_natCast X 8]
  exact (hu.weaken h.one (by push_cast;linarith [h.stop,ppm_small])).le

omit h in
theorem arch_size (ha : Arch n₁ C P Q Y) : Y^2*(P*Q) ≤ n₁*C^2 := by
  have hh := congrArg (· ^ (2:ℕ)) ha.eq
  simp only [mul_pow,Real.sq_sqrt (mul_nonneg ha.pp.le ha.qp.le),Real.sq_sqrt (Nat.cast_nonneg _)]
    at hh
  have he : 1 ≤ (4:ℝ)^2*Real.pi^2 := by nlinarith [Real.pi_gt_three]
  rw [← hh,mul_assoc (((4:ℝ)^2*Real.pi^2))]
  exact le_mul_of_one_le_left (mul_nonneg (sq_nonneg _) (mul_nonneg ha.pp.le ha.qp.le)) he

end Survey

end
end
end Collisions.Levels
