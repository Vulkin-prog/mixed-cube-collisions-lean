module

public import MixedCube.ScoreVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The change from the first entry to the orthogonal projection -/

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


open Axes

def recip (x : Point) := (x.1:ℝ)⁻¹
def normal (x : Point) := (x.2:ℝ)/quad x
def adjust (F : Tube) (x : Point) := (F.det0:ℝ)*normal x*recip x

theorem adjust_exact (hx : F.Short x) (hw : det x w = F.det0) :
    (w.1:ℝ)/x.1 = position x x w - adjust F x := by
  have hp := hx.positive
  have hq := quad_pos (F.inner_pos.trans_le hx.size_bound)
  rw [position,adjust,normal,recip,← hw]
  change _ = _ / (quad x:ℝ) - _
  field_simp
  simp only [quad,det,dot]
  push_cast;ring

theorem recip_le (ht : 0 < T) (hx : T ≤ (x.1:ℝ)) : |recip x| ≤ 1/T := by
  rw [recip,abs_inv,abs_of_pos (ht.trans_le hx),one_div]
  exact inv_anti₀ ht hx

theorem recip_lip (hx : F.Short x) (hy : F.inner/2 ≤ (y.1:ℝ)) :
    |recip x - recip y| ≤ 2*motion F x y / F.inner := by
  have ht := F.inner_pos
  have hh := hx.positive
  have hp := lt_of_lt_of_le (by positivity) hy
  rw [recip,recip,inv_sub_inv hh.ne' hp.ne',abs_div,abs_mul,abs_of_pos hh,abs_of_pos hp,
    abs_sub_comm]
  exact (div_le_div₀ (size_nonneg _) (var₁ x y) (by positivity)
    (mul_le_mul hx.1 hy (by positivity) hh.le)).trans_eq (by unfold motion;field_simp)

theorem normal_le (ht : 0 < T) (hx : T ≤ size x) : |normal x| ≤ 1/T := by
  have hp := ht.trans_le hx
  have hh := quad_pos hp
  rw [normal,abs_div,abs_of_pos hh,div_le_div_iff₀ hh ht,one_mul]
  exact (mul_le_mul (size_snd _) hx ht.le hp.le).trans (by rw [← sq];exact quad_lower _)

theorem normal_diff (x y : Point) (hx : 0 < size x) (hy : 0 < size y) :
    |normal x-normal y| ≤ 4*size (x-y)/(size x*size y) := by
  have hh := quad_pos hx
  have hk := quad_pos hy
  have he : normal x-normal y = ((diff x y).2:ℝ) / ((quad x:ℝ)*quad y) := by
    rw [normal,normal,div_sub_div _ _ hh.ne' hk.ne']
    simp [diff,mul_comm]
  rw [he,abs_div,abs_of_pos (mul_pos hh hk)]
  have hs := size_nonneg (x-y)
  exact (div_le_div₀ (by positivity) ((size_snd _).trans (diff_size x y)) (by positivity)
    (mul_le_mul (quad_lower _) (quad_lower _) (sq_nonneg _) hh.le)).trans_eq
      (by field_simp)

end
end
end Collisions.Determinant
