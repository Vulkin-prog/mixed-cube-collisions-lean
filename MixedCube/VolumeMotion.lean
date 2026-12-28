module

public import MixedCube.SampleMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Summing variations with the reciprocal Jacobian -/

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


def shifted (F : Tube) (x : Point) (f : ℝ) (s : ℤ) :=
  kernel F x f s * additive (-(f*adjust F x))

theorem shifted_sum (F : Tube) (x : Point) (f : ℝ) (s : ℤ) :
    shifted F x f s = ∑ u ∈ Plane.axis F.width, sliceAt F x f s u * (recip x:ℂ) := by
  rw [shifted,kernel,sum_div,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  have he : f * sample F x s u = f*((s:ℝ)-u)/x.1 + -(f*adjust F x) := by
    unfold sample recip;ring
  rw [sliceAt,he,additive_add,recip]
  push_cast;ring

theorem Smooth.entry_lip (h : Smooth F L) (hx : F.Short x) (hy : F.inner/2 ≤ (y.1:ℝ))
    (hs : |(s:ℝ)| ≤ F.width) (hu : |(u:ℝ)| ≤ F.width) (hf : |f| ≤ L^25) :
    ‖sliceAt F x f s u * (recip x:ℂ) - sliceAt F y f s u * (recip y:ℂ)‖ ≤
      137*L^27*motion F x y / F.inner := by
  let V (x : Point) := sliceAt F x f s u
  have he : V x * (recip x:ℂ) - V y * (recip y:ℂ) =
      (V x-V y)*(recip x:ℂ)+V y*((recip x:ℂ)-(recip y:ℂ)) := by ring
  change ‖V x * _ - V y * _‖ ≤ _
  rw [he]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_eq_abs]
  have hl := h.pos
  have hv := motion_nn F x y
  have hh := F.inner_pos
  refine (add_le_add (mul_le_mul (h.slice_lip hx hy hs hu hf) (recip_le hh hx.1)
    (abs_nonneg _) (by positivity))
    (mul_le_mul (slice_norm ..) (recip_lip hx hy) (abs_nonneg _) zero_le_one)).trans ?_
  have hw := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 27) h.one) hv
  rw [mul_one_div,one_mul,← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hh.le

theorem Smooth.shifted_lip (h : Smooth F L) (hx : F.Short x) (hy : F.inner/2 ≤ (y.1:ℝ))
    (hs : |(s:ℝ)| ≤ F.width) (hf : |f| ≤ L^25) :
    ‖shifted F x f s - shifted F y f s‖ ≤ 411*L^29*motion F x y := by
  rw [shifted_sum,shifted_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun u hu =>
    h.entry_lip hx hy hs (mem_axis.mp hu) hf)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hh := F.inner_pos
  have hl := h.pos
  have hv := motion_nn F x y
  exact (mul_le_mul_of_nonneg_right ((axis_size F.length).trans
    (mul_le_mul_of_nonneg_left h.width (by norm_num))) (by positivity)).trans_eq (by field_simp;ring)

end
end
end Collisions.Determinant
