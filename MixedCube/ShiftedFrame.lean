module

public import MixedCube.SmoothedEstimate
public import MixedCube.GateCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # An exact finite box for every displacement of the second column -/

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


structure Room (F : Tube) (R : ℝ) : Prop where
  outer : F.outer ≤ R
  wide : 2*F.width ≤ R
  tall : |(F.det0:ℝ)|+F.outer*(2*F.width) ≤ R*F.inner

theorem Room.bound (hr : Room F R) (hw : det x w = F.det0) (hs : |(s:ℝ)| ≤ F.width)
    (hx : F.Short x) (hu : |((w.1+s:ℤ):ℝ)| ≤ F.width) :
    size w ≤ R := by
  have ha : |(w.1:ℝ)| ≤ 2*F.width := by
    have hh := abs_sub ((w.1+s:ℤ):ℝ) (s:ℝ)
    rw [Int.cast_add,add_sub_cancel_right] at hh
    rw [Int.cast_add] at hu
    linarith
  refine max_le (ha.trans hr.wide) ?_
  rw [← true_height hx.pos hw,ordinate,abs_div,abs_of_pos hx.positive,div_le_iff₀ hx.positive]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  exact (add_le_add_right (mul_le_mul ((size_snd _).trans hx.2) ha (abs_nonneg _)
    F.outer_pos.le) _).trans (hr.tall.trans
      (mul_le_mul_of_nonneg_left hx.1 (F.outer_pos.le.trans hr.outer)))

theorem Room.sharp (hr : Room F R) (hw : det x w = F.det0) (hg : inRegion F.gates x w) :
    F.Short x ∧ size w ≤ R := by
  obtain ⟨hx,hu⟩ := F.score_support (x := x) (u := w.1) (by rw [F.score_actual hw hg];simp)
  exact ⟨hx,hr.bound hw (s := 0) (by simpa using F.width_pos.le) hx
    (by simpa using (mem_axis.mp hu))⟩

theorem entry_complete (hp : primitive x) (hx : 0 < x.1) (hv : det x v = D₀)
    (hw : det x w = D₀) :
    x.1 ∣ w.1-v.1 ∧ entryAt x v w.1 = w := by
  have hl : liftAt x v D₀ 1 v := ⟨hv,Int.modEq_one,Int.modEq_one⟩
  have hl' : liftAt x v D₀ 1 w := ⟨hw,Int.modEq_one,Int.modEq_one⟩
  obtain ⟨j,rfl⟩ := lift_progression hp hl hl'
  simp only [entryAt,one_mul,shift,add_sub_cancel_left,dvd_mul_left,
    Int.mul_ediv_cancel _ hx.ne',and_self]

theorem read_ne (h : (F.score x u:ℂ)*readAt W₀ x v (u-s) ≠ 0) :
    F.Short x ∧ x.1 ∣ u-s-v.1 ∧ (entryAt x v (u-s)).1+s = u := by
  have ht := F.score_support (x := x) (u := u) fun he => h (by rw [he];simp)
  have hd : x.1 ∣ u-s-v.1 := by
    by_contra hn
    simp [readAt,hn] at h
  refine ⟨ht.1,hd,?_⟩
  simp only [entryAt,shift,Int.ediv_mul_cancel hd]
  ring

theorem shifted_row (hr : Room F R) (hp : primitive x) (hv : det x v = F.det0)
    (hs : |(s:ℝ)| ≤ F.width) (W : Point → Point → ℂ) :
    rowSum F x v W s =
      ∑ w ∈ square R with det x w = F.det0, (F.score x (w.1+s):ℂ)*W x w := by
  refine sum_bij_ne_zero (fun u _ _ => entryAt x v (u-s)) ?_ ?_ ?_ ?_
  · intro u hu h
    obtain ⟨hx,_,he⟩ := read_ne h
    have hd : det x (entryAt x v (u-s)) = F.det0 := (shift_det ..).trans hv
    exact mem_filter.mpr ⟨size_le.mp (hr.bound hd hs hx (by rw [he];exact mem_axis.mp hu)),hd⟩
  · intro u _ h t _ h' he
    rw [← (read_ne h).2.2,he];exact (read_ne h').2.2
  · intro w hw h
    obtain ⟨hx,hu⟩ := F.score_support (x := x) (u := w.1+s) (fun he => h (by rw [he];simp))
    obtain ⟨hd,he⟩ := entry_complete hp hx.pos hv (mem_filter.mp hw).2
    exact ⟨_,hu,by rw [add_sub_cancel_right,readAt,ite_eq_left hd,he];exact h,
      by rw [add_sub_cancel_right,he]⟩
  intro u hu h
  rw [readAt,ite_eq_left (read_ne h).2.1,(read_ne h).2.2]

end
end
end Collisions.Determinant
