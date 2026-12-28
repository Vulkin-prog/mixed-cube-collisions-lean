module

public import MixedCube.SpectralInsertion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Normalizing only the seven equal entries of the mixed cube -/

namespace Collisions.ModelBound
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter MeasureTheory Separate Shifts Mass Cube
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance PrimeVariance.LargeSieve PrimeVariance.Height

variable {p R q d l r i j g k w z : ℕ} {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ} {s : Band} {f : Frequency}
    {Y : Series ι} {t u v y : ℝ} {J : ℕ} {P : Finset Frequency}

variable {τ Λ : ℕ → ℝ}

variable {γ σ u ρ : ℝ} [NeZero p] {G₁ G₂ : ZMod p → ℂ}

theorem sub_four (x y : ℂ) : ‖x - y‖^4 ≤ 8*(‖x‖^4 + ‖y‖^4) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 4).trans ?_
  have h : (‖x‖+‖y‖)^2 ≤ 2*(‖x‖^2+‖y‖^2) := by nlinarith [sq_nonneg (‖x‖-‖y‖)]
  nlinarith only [pow_le_pow_left₀ (sq_nonneg _) h 2,sq_nonneg (‖x‖^2-‖y‖^2)]

theorem fourth_sub (hf : Fourth F A) (hg : Fourth G A) : Fourth (F-G) (2*A) := by
  unfold Fourth at *
  refine (expect_le_expect fun x _ => sub_four (F x) (G x)).trans ?_
  rw [← mul_expect,expect_add_distrib]
  linarith

theorem fourth_unit (hf : Fourth F A) (ha : 0 < A) : Fourth (attenuate A F) 1 := by
  unfold Fourth at *
  simp only [attenuate,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg ha.le,
    mul_pow,inv_pow,← mul_expect,one_pow]
  exact (mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))

theorem insertion_scale (ha : 0 < A) (G F : ZMod p → ℂ) :
    ‖insertAt 3 G F‖ = A^7 * ‖insertAt 3 G (attenuate A F)‖ := by
  have he : insertAt 3 G (attenuate A F) = ((A:ℂ)⁻¹)^7 * insertAt 3 G F := by
    rw [expose_origin,expose_origin,mul_expect]
    exact expect_congr rfl fun x _ => by rw [attenuate_remainder];ring
  rw [he,norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg ha.le,inv_pow,
    ← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

theorem scale_bound (ha : 0 < A) (F G : ZMod p → ℂ)
    (hu : ‖insertAt 3 G (attenuate A F)‖ ≤ T * gowersNorm 3 (attenuate A F)^4) :
    ‖insertAt 3 G F‖ ≤ A^3*T*gowersNorm 3 F^4 := by
  rw [insertion_scale ha]
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_
  unfold attenuate
  rw [gowersNorm_const_mul 2,norm_inv,Complex.norm_real,Real.norm_of_nonneg ha.le]
  field_simp

end
end
end Collisions.ModelBound
