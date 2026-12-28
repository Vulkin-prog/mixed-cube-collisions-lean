module

public import MixedCube.TubeScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Local motion of a displaced integral threshold -/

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


theorem Smooth.ord_lip (h : Smooth F L) (hx : F.Short x) (hu : |(u:ℝ)| ≤ F.width)
    (hy : F.inner/2 ≤ (y.1:ℝ)) :
    |ordinate F.det0 x u - ordinate F.det0 y u| ≤ 4*L^2*size (x-y) := by
  have ht := F.inner_pos
  have hy' := lt_of_lt_of_le (by positivity) hy
  have hx' := hx.positive
  have he : (ordinate F.det0 x u - ordinate F.det0 y u)*y.1 =
      ordinate F.det0 x u*((y.1:ℝ)-x.1)+((x.2:ℝ)-y.2)*u := by
    unfold ordinate
    field_simp;ring
  have hh := size_nonneg (x-y)
  rw [← mul_le_mul_iff_left₀ hy']
  rw [show |ordinate F.det0 x u - ordinate F.det0 y u| * y.1 =
      |(ordinate F.det0 x u - ordinate F.det0 y u)*y.1| by rw [abs_mul,abs_of_pos hy'],he]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_sub_comm (y.1:ℝ)]
  refine (add_le_add (mul_le_mul (h.ord hx hu) (var₁ _ _) (abs_nonneg _) (by positivity))
    (mul_le_mul (var₂ _ _) (hu.trans h.width) (abs_nonneg _) hh)).trans ?_
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 4*L^2*size (x-y)))

theorem linear_lip (v x y : Point) :
    |((dot v x:ℤ):ℝ) - (dot v y:ℤ)| ≤ 2*size v*size (x-y) := by
  have he : dot v (x-y) = dot v x - dot v y := by simp [dot];ring
  rw [← Int.cast_sub,← he]
  exact dot_bound le_rfl le_rfl

theorem Smooth.gap_lip (h : Smooth F L) (hx : F.Short x) (hu : |(u:ℝ)| ≤ F.width)
    (hy : F.inner/2 ≤ (y.1:ℝ)) (hb : b₁ ∈ F.gates) :
    |b₁.gap F.det0 x u - b₁.gap F.det0 y u| ≤ 6*L^6*size (x-y) := by
  have he : b₁.gap F.det0 x u - b₁.gap F.det0 y u =
      ((dot b₁.left x:ℤ):ℝ) - (dot b₁.left y:ℤ) +
      (b₁.right.2:ℝ)*(ordinate F.det0 x u - ordinate F.det0 y u) := by unfold Gate.gap;ring
  rw [he]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  have hl := h.pos
  have hd := size_nonneg (x-y)
  refine (add_le_add ((linear_lip ..).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.left _ hb) (by norm_num : (0:ℝ) ≤ 2)) hd))
    (mul_le_mul ((size_snd _).trans (h.right _ hb)) (h.ord_lip hx hu hy)
      (abs_nonneg _) (by positivity))).trans_eq ?_
  ring

end
end
end Collisions.Determinant
