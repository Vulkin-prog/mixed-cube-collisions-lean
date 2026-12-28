module

public import MixedCube.FiniteCube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Choosing the auxiliary power uniformly up to the open endpoints -/

namespace Collisions.Cube
open Finset Complements Rows Amplification Sampling.Cubes Spectrum Products Insertion Filter
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate

variable {M N X T V Y Z R A B σ u γ ε η : ℝ} {a b : ℤ → ℂ}
  {m n i j k v r s : ℤ} {S : Finset ℤ}

variable {p : ℕ} [NeZero p] {h y l t x : ZMod p} {F G : ZMod p → ℂ}
  {H : Finset (ZMod p)} {ξ : ZMod p → ZMod p}


def sigmaStar (γ : ℝ) := min (γ/8) (1/40)

theorem margins_exist (hs : σ < sigmaStar γ) (hu : 5*σ < 4*u) (he : 0 < ε) :
    ∃ w : ℝ, 0 < w ∧ w < ε ∧ 2052*w+8*σ ≤ γ ∧ 4116*w+40*σ ≤ 1 ∧ 17*w+5*σ ≤ 4*u := by
  obtain ⟨hl,hr⟩ := lt_min_iff.mp hs
  have ha : 0 < (γ-8*σ)/2052 := by linarith
  have hb : 0 < (1-40*σ)/4116 := by linarith
  have hc : 0 < (4*u-5*σ)/17 := by linarith
  obtain ⟨w,hw,hh⟩ := exists_between (lt_min he (lt_min ha (lt_min hb hc)))
  simp only [lt_min_iff] at hh
  exact ⟨w,hw,hh.1,by linarith [hh.2.1],by linarith [hh.2.2.1],by linarith [hh.2.2.2]⟩

theorem cube_margins {w : ℝ} (hx : 1 ≤ X) (hl : 2052*w+8*σ ≤ γ)
    (hr : 4116*w+40*σ ≤ 1) (hu : 17*w+5*σ ≤ 4*u)
    (hf : gowersNorm 2 F ≤ X^(-u)) :
    (X^w)^2052*(X^(σ/2))^16 ≤ X^γ ∧ (X^w)^4116*(X^(σ/2))^80 ≤ X ∧
    (X^w)^17*(X^(σ/2))^10*gowersNorm 2 F^4 ≤ 1 := by
  have hp := zero_lt_one.trans_le hx
  refine ⟨?_,?_,?_⟩
  · rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num;linarith)
  · rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    exact le_trans (Real.rpow_le_rpow_of_exponent_le hx
      (show _ ≤ (1:ℝ) by norm_num;linarith)) (Real.rpow_one X).le
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gowersNorm_nonneg 1 _) hf 4)
      (by positivity)).trans ?_
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,
      ← Real.rpow_add hp,← Real.rpow_add hp]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num;linarith)

end
end
end Collisions.Cube
