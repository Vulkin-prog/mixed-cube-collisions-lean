module

public import MixedCube.ScaleReserve
public import KloostermanComplements.IndexSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A common integer horizon for all the quadratic cuts -/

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


def horizon (Y : ℝ) := ⌈Y^9⌉₊
def cutoff (L : ℝ) := ⌈L^20⌉₊

theorem Reserve.ylarge (h : Reserve L Y U) : 1000000 ≤ Y := by
  rw [h.scale];exact h.large.trans (le_self_pow₀ h.one (by decide))

theorem Reserve.horizon_bounds (h : Reserve L Y U) :
    Y^9 ≤ horizon Y ∧ (horizon Y:ℝ) ≤ Y^10 := by
  have ht := zero_lt_one.trans_le h.counts.scale
  refine ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by positivity : 0 ≤ Y^9)).le.trans ?_⟩
  rw [show (10:ℕ) = 9+1 by rfl,pow_succ' Y 9]
  nlinarith [h.ytwo,one_le_pow₀ (n := 9) h.counts.scale]

theorem Reserve.cutoff_bounds (h : Reserve L Y U) :
    L^20 ≤ cutoff L ∧ (cutoff L:ℝ) ≤ L^21 := by
  have ht := h.pos
  refine ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by positivity : 0 ≤ L^20)).le.trans ?_⟩
  rw [show (21:ℕ) = 20+1 by rfl,pow_succ' L 20]
  nlinarith [h.large,one_le_pow₀ (n := 20) h.one]

theorem test_height (h : Reserve L Y U) (hu : |(u:ℝ)| ≤ Y^2)
    (hx : size x ≤ Y^2) (ha : b₁.bounded Y) (hb : |(b₁.level:ℝ)| ≤ Y^4)
    (hi : |(s:ℝ)| ≤ Y^4) (hd : |(D₀:ℝ)| ≤ Y^4) :
    |b₁.poly D₀ s u x| ≤ (horizon Y:ℤ) := by
  have ht := zero_lt_one.trans_le h.counts.scale
  have hz : |((b₁.right.1*u-b₁.level-s:ℤ):ℝ)| ≤ 3*Y^4 := by
    rw [Int.cast_sub,Int.cast_sub,Int.cast_mul]
    refine (abs_sub ..).trans ((add_le_add (abs_sub ..) hi).trans ?_)
    rw [abs_mul]
    refine (add_le_add_left (add_le_add (mul_le_mul ((size_fst _).trans ha.2) hu
      (abs_nonneg _) (sq_nonneg _)) hb) _).trans_eq (by ring)
  have he (r t : ℝ) (hr : |r| ≤ 3*Y^4) (ht : |t| ≤ Y^2) : |r*t| ≤ 3*Y^6 := by
    rw [abs_mul]
    exact (mul_le_mul hr ht (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hf : |((dot b₁.left x:ℤ):ℝ)| ≤ 3*Y^4 :=
    (dot_bound ha.1 hx).trans (by nlinarith [pow_nonneg ht.le 4])
  have hg : |(b₁.right.2:ℝ)*u| ≤ 3*Y^4 := by
    rw [abs_mul]
    exact (mul_le_mul ((size_snd _).trans ha.2) hu (abs_nonneg _) (sq_nonneg _)).trans
      (by nlinarith [pow_nonneg ht.le 4])
  apply (Int.cast_le (R := ℝ)).mp
  rw [Int.cast_abs,Int.cast_natCast,Gate.poly,Int.cast_add,Int.cast_add,Int.cast_add,
    Int.cast_mul,Int.cast_mul,Int.cast_mul,Int.cast_mul,Int.cast_mul,mul_comm (b₁.right.2:ℝ) (D₀:ℝ)]
  refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) (he _ _ (by linarith [abs_nonneg (D₀:ℝ)])
    ((size_snd _).trans ha.2))).trans ?_)
  refine (add_le_add_left (add_le_add (abs_add_le ..) (he _ _ hg ((size_snd _).trans hx))) _).trans ?_
  refine (add_le_add_left (add_le_add_left (add_le_add (he _ _ hf ((size_fst _).trans hx))
    (he _ _ hz ((size_fst _).trans hx))) _) _).trans ?_
  refine le_trans ?_ h.horizon_bounds.1
  have hh : 12 ≤ Y^3 := (by linarith [h.ylarge] : 12 ≤ Y).trans (le_self_pow₀ h.counts.scale (by decide))
  exact le_trans (le_of_eq (by ring : _ = 12*Y^6))
    ((mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by ring))

end
end
end Collisions.Determinant
