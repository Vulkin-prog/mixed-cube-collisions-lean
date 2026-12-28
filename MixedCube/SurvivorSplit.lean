module

public import MixedCube.Survivors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A single-frequency upper bound on each face -/

namespace Collisions.Cube
open Finset Complements Rows Amplification Sampling.Cubes Spectrum Products Insertion
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate

variable {M N X T V Y Z R A B σ u γ ε η : ℝ} {a b : ℤ → ℂ}
  {m n i j k v r s : ℤ} {S : Finset ℤ}

variable {p : ℕ} [NeZero p] {h y l t x : ZMod p} {F G : ZMod p → ℂ}
  {H : Finset (ZMod p)} {ξ : ZMod p → ZMod p}


theorem row_cauchy (h : ZMod p) (L : ZMod p → ℝ) (ht : 0 ≤ T)
    (hL : ∑ t, (L t)^2 ≤ T^2) :
    ∑ t, L t*(sizeB F h t)^2 ≤ T*(gowersNorm 2 (multiplicativeDerivative F h))^2 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← pow_mul,show 2*2 = (4:ℕ) by decide,gowers_two]
  refine (sum_mul_sq_le_sq_mul_sq univ L (fun t => (sizeB F h t)^2)).trans ?_
  simp only [sizeB,← sq]
  exact mul_le_mul_of_nonneg_right hL (by positivity)

theorem top_nonneg : 0 ≤ topA G F H ξ h := by
  unfold topA sizeA; split <;> positivity

theorem Choice.term (hc : Choice G F H ξ Y) (hy : 0 < Y) (h t : ZMod p) :
    sizeA G F h t * (sizeB F h t)^3 ≤
      1/Y*(sizeA G F h t*(sizeB F h t)^2) +
      topA G F H ξ h*(sizeB F h t*(sizeB F h t)^2) := by
  have ha : 0 ≤ sizeA G F h t := norm_nonneg _
  have hb : 0 ≤ sizeB F h t := norm_nonneg _
  have ht := top_nonneg (G := G) (F := F) (H := H) (ξ := ξ) (h := h)
  rcases le_total (sizeB F h t) (1/Y) with hl | hl
  · have hh := mul_le_mul_of_nonneg_right hl (mul_nonneg ha (sq_nonneg (sizeB F h t)))
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ topA G F H ξ h*(sizeB F h t*(sizeB F h t)^2))).trans' (by linarith)
  · have hh := mul_le_mul_of_nonneg_right (hc.major h t hl) (mul_nonneg hb (sq_nonneg (sizeB F h t)))
    exact (le_add_of_nonneg_left (by positivity : 0 ≤ 1/Y*(sizeA G F h t*(sizeB F h t)^2))).trans' (by linarith)

def faceNorm (F : ZMod p → ℂ) (h : ZMod p) := gowersNorm 2 (multiplicativeDerivative F h)^2

theorem Choice.face (hc : Choice G F H ξ Y) (hy : 0 < Y)
    (hF : Fourth F 1) (ht : 0 ≤ T) (hG : Fourth G T) (h : ZMod p) :
    ‖insertAt 2 (crossDerivative G F h) (multiplicativeDerivative F h)‖ ≤
      T/Y*faceNorm F h + topA G F H ξ h * faceNorm F h := by
  refine (square_modulus _ _).trans ((sum_le_sum (fun t _ => hc.term hy h t)).trans ?_)
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have h1 := row_cauchy (F := F) h (sizeA G F h) ht (fourth_mode hG hF h)
  have h2 := row_cauchy (F := F) h (sizeB F h) zero_le_one (fourth_mode hF hF h)
  rw [one_mul] at h2
  rw [show T/Y = 1/Y*T by ring,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
    (mul_le_mul_of_nonneg_left h2 top_nonneg)

end
end
end Collisions.Cube
