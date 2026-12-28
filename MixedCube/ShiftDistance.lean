module

public import MixedCube.ShiftedReadingSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Where an integral displacement can change the truth value of a test -/

namespace Collisions.Determinant
open Finset Real Filter Complements Plane Columns Sampling.Cubes Peaks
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

variable [NeZero m] {R₀ : Finset (Residue m)} {I₀ : Finset ℤ}
  {j₀ : ZMod m} {τ : Residue m} {v₀ : (ZMod m)ˣ}

variable {W₀ : Point → Point → ℂ} {χ : Point → ℂ}


def Gate.movement (b : Gate) (F : Tube) :=
  (|(b.right.1:ℝ)|+|(b.right.2:ℝ)| * (F.outer/F.inner))*(F.depth*(F.step:ℝ))

theorem Gate.change (hx : F.Short x) (b : Gate) (u : ℤ) (v : F.Sample) :
    |b.gap F.det0 x (u+displacement v)-b.gap F.det0 x u| ≤ b.movement F := by
  have he : b.gap F.det0 x (u+displacement v)-b.gap F.det0 x u =
      ((b.right.1:ℝ)+(b.right.2:ℝ)*(x.2/x.1:ℝ))*displacement v := by
    unfold gap ordinate;push_cast;ring
  have hh : |(x.2/x.1:ℝ)| ≤ F.outer/F.inner := by
    rw [abs_div,abs_of_pos hx.positive]
    exact div_le_div₀ F.outer_pos.le ((size_snd _).trans hx.2) F.inner_pos hx.1
  rw [he,abs_mul,movement]
  have ht := F.inner_pos
  have hu := F.outer_pos
  refine mul_le_mul ((abs_add_le ..).trans ?_) (shift_price v) (abs_nonneg _) (by positivity)
  rw [abs_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hh (abs_nonneg _)) _

structure Boundary (F : Tube) (Y R E : ℝ) : Prop where
  scale : 2 ≤ Y
  room : Room F R
  side : R ≤ Y^2
  nonzero : F.det0 ≠ 0
  height : |(F.det0:ℝ)| ≤ Y^4
  normals : ∀ b ∈ F.gates, b.moving ∧ b.bounded Y
  thickness : 1 ≤ E
  drift : ∀ b ∈ F.gates, b.movement F+F.levels ≤ E

def Gate.near (b : Gate) (x w : Point) (E : ℝ) :=
  |((b.levelAt x w-b.level:ℤ):ℝ)| ≤ E

theorem Boundary.far (h : Boundary F Y R E) (hd : det x w = F.det0)
    (hx : F.Short x) (hn : ∀ b ∈ F.gates, ¬ b.near x w E)
    (v : F.Sample) (i : Fin F.levels) :
    F.admits i x (w.1+displacement v) ↔ inRegion F.gates x w := by
  rw [← check_exact hd,Tube.admits,check,check]
  refine and_congr_right (fun _ => forall_congr' (fun b => forall_congr' (fun hb => ?_)))
  have ht : E < |b.gap F.det0 x w.1| := by
    rw [b.actual hx.pos hd,← Int.cast_sub]
    exact lt_of_not_ge (hn b hb)
  have hc := abs_le.mp (b.change hx w.1 v)
  have hh := h.drift b hb
  have hi : (i.val:ℝ) < F.levels := by exact_mod_cast i.isLt
  have hi' : 0 ≤ (i.val:ℝ) := Nat.cast_nonneg _
  rw [Int.cast_natCast,Int.cast_zero]
  rcases lt_abs.mp ht with hh'|hh' <;> constructor <;> intro hj <;> linarith [h.thickness]

theorem Boundary.support (h : Boundary F Y R E) (hd : det x w = F.det0)
    (he : discrepancy F x w ≠ 0) : ∃ b ∈ F.gates, b.near x w E := by
  by_contra! hn
  apply he
  by_cases hx : F.Short x
  · have hs (v : F.Sample) (i : Fin F.levels) := h.far hd hx hn v i
    by_cases hg : inRegion F.gates x w <;>
      simp [discrepancy,Tube.smoothValue,Tube.score,hs,hg]
  have hg : ¬ inRegion F.gates x w := fun hg => hx (h.room.sharp hd hg).1
  have ht (u : ℤ) : F.score x u = 0 := by_contra fun ht => hx (F.score_support ht).1
  simp [discrepancy,Tube.smoothValue,ht,hg]

end
end
end Collisions.Determinant
