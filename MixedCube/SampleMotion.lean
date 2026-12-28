module

public import MixedCube.RatioMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The phase and the averaged amplitude before summing in the fibre -/

namespace Collisions.Determinant
open Finset Real Filter Complements Plane Columns Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable {q g e c r₀ : ℕ} {u t s D₀ : ℤ} {T A C K₀ E ρ Z I P : ℝ} {β α w v : Point}

variable {G : Finset Gate} {b₁ : Gate} {Ω : Finset Point} {ω : Point → Point} {Q : Quad p}

variable {C₀ F : Tube} {b₂ : Gate} {δ₁ : ℤ}

variable {f : ℝ} {a₁ a₂ : ℝ} {i : Fin F.levels}


def sliceAt (F : Tube) (x : Point) (f : ℝ) (s u : ℤ) :=
  (F.score x u:ℂ)*additive (f*sample F x s u)

theorem slice_norm (F : Tube) (x : Point) (f : ℝ) (s u : ℤ) :
    ‖sliceAt F x f s u‖ ≤ 1 := by
  rw [sliceAt,norm_mul,additive_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (F.score_nonneg _ _)]
  exact F.score_le _ _

theorem Smooth.phase_lip (h : Smooth F L) (hx : F.Short x) (hy : F.inner/2 ≤ (y.1:ℝ))
    (hs : |(s:ℝ)| ≤ F.width) (hu : |(u:ℝ)| ≤ F.width) (hf : |f| ≤ L^25) :
    ‖additive (f*sample F x s u)-additive (f*sample F y s u)‖ ≤
      128*L^27*motion F x y := by
  have hp := h.pos
  have hv := motion_nn F x y
  refine (additive_lip ..).trans ?_
  rw [← mul_sub,abs_mul]
  have hπ : 2*π ≤ 8 := by linarith [Real.pi_lt_d2]
  exact (mul_le_mul hπ (mul_le_mul hf (h.sample_lip hx hy hs hu) (abs_nonneg _)
    (by positivity)) (by positivity) (by norm_num)).trans_eq (by ring)

theorem Smooth.slice_lip (h : Smooth F L) (hx : F.Short x) (hy : F.inner/2 ≤ (y.1:ℝ))
    (hs : |(s:ℝ)| ≤ F.width) (hu : |(u:ℝ)| ≤ F.width) (hf : |f| ≤ L^25) :
    ‖sliceAt F x f s u - sliceAt F y f s u‖ ≤ 135*L^27*motion F x y := by
  unfold sliceAt
  have hv := motion_nn F x y
  have hb : ‖(F.score y u:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (F.score_nonneg _ _)]
    exact F.score_le _ _
  refine (Axes.variation_product (additive_norm _).le hb).trans ?_
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine (add_le_add (h.score_lip hx hu hy) (h.phase_lip hx hy hs hu hf)).trans ?_
  have hw := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by decide : 26 ≤ 27)) hv
  linarith

end
end
end Collisions.Determinant
