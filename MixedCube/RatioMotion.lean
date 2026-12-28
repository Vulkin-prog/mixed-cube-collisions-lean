module

public import MixedCube.ReciprocalMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Variation at a fixed discrete integration point -/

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


theorem normal_lip (hx : F.Short x) (hy : F.inner/2 ≤ (y.1:ℝ)) :
    |normal x-normal y| ≤ 8*motion F x y / F.inner := by
  have ht := F.inner_pos
  have hh := ht.trans_le hx.size_bound
  have hk := hy.trans ((le_abs_self _).trans (size_fst _))
  refine (normal_diff x y hh (lt_of_lt_of_le (by positivity) hk)).trans ?_
  have hxy := size_nonneg (x-y)
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul hx.size_bound hk (by positivity) hh.le)).trans_eq (by unfold motion;field_simp;ring)

theorem Smooth.adjust_lip (h : Smooth F L) (hx : F.Short x) (hy : F.inner/2 ≤ (y.1:ℝ)) :
    |adjust F x-adjust F y| ≤ 12*L^2*motion F x y := by
  have ht := F.inner_pos
  have hy' := hy.trans ((le_abs_self _).trans (size_fst _))
  have hv := motion_nn F x y
  have he : adjust F x-adjust F y = (F.det0:ℝ)*
      ((normal x-normal y)*recip x+normal y*(recip x-recip y)) := by unfold Determinant.adjust;ring
  rw [he,abs_mul]
  have ha := (abs_add_le ((normal x-normal y)*recip x) (normal y*(recip x-recip y)))
  rw [abs_mul,abs_mul] at ha
  have hb := ha.trans (add_le_add (mul_le_mul (normal_lip hx hy)
    (recip_le ht hx.1) (abs_nonneg _) (by positivity))
    (mul_le_mul (normal_le (by positivity) hy') (recip_lip hx hy) (abs_nonneg _) (by positivity)))
  exact (mul_le_mul h.boundary hb (abs_nonneg _) (by positivity)).trans_eq (by field_simp;ring)

def sample (F : Tube) (x : Point) (s u : ℤ) := ((s:ℝ)-u)*recip x - adjust F x

theorem Smooth.sample_lip (h : Smooth F L) (hx : F.Short x) (hy : F.inner/2 ≤ (y.1:ℝ))
    (hs : |(s:ℝ)| ≤ F.width) (hu : |(u:ℝ)| ≤ F.width) :
    |sample F x s u - sample F y s u| ≤ 16*L^2*motion F x y := by
  have hv := motion_nn F x y
  have ht := F.inner_pos
  rw [sample,sample,sub_sub_sub_comm,← mul_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have ha : |(s:ℝ)-u| ≤ 2*(L^2*F.inner) :=
    (abs_sub _ _).trans ((add_le_add (hs.trans h.width) (hu.trans h.width)).trans_eq
      (two_mul _).symm)
  exact (add_le_add (mul_le_mul ha (recip_lip hx hy) (abs_nonneg _) (by positivity))
    (h.adjust_lip hx hy)).trans_eq (by field_simp;ring)

end
end
end Collisions.Determinant
