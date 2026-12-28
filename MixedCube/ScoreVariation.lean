module

public import MixedCube.GateVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Comparing simultaneous threshold averages without a product loss -/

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


def motion (F : Tube) (x y : Point) := size (x-y)/F.inner

theorem motion_nn (F : Tube) (x y : Point) : 0 ≤ motion F x y :=
  div_nonneg (size_nonneg _) F.inner_pos.le

theorem Smooth.score_lip (h : Smooth F L) (hx : F.Short x) (hu : |(u:ℝ)| ≤ F.width)
    (hy : F.inner/2 ≤ (y.1:ℝ)) :
    |F.score x u - F.score y u| ≤ 7*L^26*motion F x y := by
  by_cases he : x = y
  · subst y;simp [motion,size]
  have h₀ := F.inner_pos
  have hd : 1 ≤ size (x-y) := size_one (sub_ne_zero.mpr he)
  have hl := h.one
  have hp := h.pos
  have hb : 1 ≤ L^6*size (x-y) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl) hd
  let k := ⌈6*L^6*size (x-y)⌉₊
  have hk : (k:ℝ) ≤ 7*L^6*size (x-y) := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ 6*L^6*size (x-y))
    unfold k;linarith
  have hc : |F.score x u - F.score y u| ≤ k / (F.levels:ℝ) := by
    have hs (b : Gate) (hb : b ∈ F.gates) :
        |b.gap F.det0 x u - b.gap F.det0 y u| ≤ k :=
      (h.gap_lip hx hu hy hb).trans (Nat.le_ceil _)
    have hy' : 0 < y.1 := Int.cast_pos.mp (lt_of_lt_of_le (by positivity) hy)
    rw [abs_sub_le_iff]
    exact ⟨F.increment x y u hy' k (fun b hb => (le_abs_self _).trans
      ((abs_sub_comm ..).trans_le (hs b hb))),
      F.increment y x u hx.pos k (fun b hb => (le_abs_self _).trans (hs b hb))⟩
  refine hc.trans ?_
  have hδ := F.levels_pos
  rw [motion,← mul_div_assoc,div_le_div_iff₀ hδ h₀]
  exact (mul_le_mul hk h.long h₀.le (by linarith)).trans_eq (by ring)

end
end
end Collisions.Determinant
