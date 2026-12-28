module

public import MixedCube.ThresholdShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Scale conditions for a single determinant after taking content -/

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


structure Smooth (F : Tube) (L : ℝ) : Prop where
  large : 1000000 ≤ L
  radius : L^4798 ≤ F.inner
  box : F.outer ≤ L^4802
  tall : F.width ≤ L^4801
  width : F.width ≤ L^2*F.inner
  volume : |(F.det0:ℝ)|+F.outer*F.width ≤ L^2*F.inner^2
  levels : L^4782 ≤ F.levels
  stride : L^4778 ≤ F.step
  depth : F.depth = 6000
  travel : F.depth*(F.step:ℝ) ≤ F.width
  left : ∀ b ∈ F.gates, size b.left ≤ L^6
  right : ∀ b ∈ F.gates, size b.right ≤ L^4

theorem Smooth.one (h : Smooth F L) : 1 ≤ L := by linarith [h.large]

theorem Smooth.pos (h : Smooth F L) : 0 < L := zero_lt_one.trans_le h.one

theorem Smooth.long (h : Smooth F L) : F.inner ≤ L^20 * F.levels := by
  refine F.nested.trans (h.box.trans ?_)
  rw [show (4802:ℕ) = 20+4782 by rfl,pow_add]
  exact mul_le_mul_of_nonneg_left h.levels (pow_nonneg h.pos.le _)

theorem Smooth.boundary (h : Smooth F L) : |(F.det0:ℝ)| ≤ L^2*F.inner^2 :=
  (le_add_of_nonneg_right (mul_nonneg F.outer_pos.le F.width_pos.le)).trans h.volume

theorem Tube.Short.size_bound (hx : F.Short x) : F.inner ≤ size x :=
  hx.1.trans ((le_abs_self _).trans (size_fst _))

theorem Tube.Short.positive (hx : F.Short x) : 0 < (x.1:ℝ) := F.inner_pos.trans_le hx.1

theorem Smooth.ord (h : Smooth F L) (hx : F.Short x) (hu : |(u:ℝ)| ≤ F.width) :
    |ordinate F.det0 x u| ≤ L^2*F.inner := by
  rw [ordinate,abs_div,abs_of_pos hx.positive,div_le_iff₀ hx.positive]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  have hw := (size_snd _).trans hx.2
  refine (add_le_add_right (mul_le_mul hw hu (abs_nonneg _) F.outer_pos.le) _).trans ?_
  exact h.volume.trans (by rw [sq F.inner,← mul_assoc];exact mul_le_mul_of_nonneg_left hx.1 (mul_nonneg (sq_nonneg _) F.inner_pos.le))

theorem var₁ (x y : Point) : |(x.1:ℝ)-y.1| ≤ size (x-y) := by
  simpa only [Prod.fst_sub,Int.cast_sub] using size_fst (x-y)

theorem var₂ (x y : Point) : |(x.2:ℝ)-y.2| ≤ size (x-y) := by
  simpa only [Prod.snd_sub,Int.cast_sub] using size_snd (x-y)

theorem dist_symm (x y : Point) : size (x-y) = size (y-x) := by
  simp [size,abs_sub_comm]

theorem raised (hx : F.Short x) (hxy : size (x-y) ≤ F.inner/2) :
    F.inner/2 ≤ (y.1:ℝ) := by
  linarith [hx.1,(le_abs_self _).trans (var₁ x y)]

end
end
end Collisions.Determinant
