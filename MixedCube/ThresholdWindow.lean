module

public import MixedCube.DeterminantGates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # One common discrete displacement for all thresholds -/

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


structure Tube where
  gates : Finset Gate
  det0 : ℤ
  inner : ℝ
  outer : ℝ
  width : ℝ
  levels : ℕ
  step : ℕ
  depth : ℕ
  inner_pos : 0 < inner
  nested : inner ≤ outer
  length : 1 ≤ width
  many : 0 < levels
  stride : 0 < step
  confines : ∀ x u (i : Fin levels), check gates det0 i x u →
    inner ≤ (x.1:ℝ) ∧ size x ≤ outer ∧ |(u:ℝ)| ≤ width

namespace Tube
variable (F : Tube)

instance : NeZero F.levels := ⟨F.many.ne'⟩
instance : NeZero F.step := ⟨F.stride.ne'⟩

theorem outer_pos : 0 < F.outer := F.inner_pos.trans_le F.nested
theorem width_pos : 0 < F.width := zero_lt_one.trans_le F.length
theorem levels_pos : 0 < (F.levels:ℝ) := by exact_mod_cast F.many
theorem step_pos : 0 < (F.step:ℝ) := by exact_mod_cast F.stride

def admits (i : Fin F.levels) (x : Point) (u : ℤ) := check F.gates F.det0 i x u

def score (x : Point) (u : ℤ) : ℝ :=
  𝔼 i : Fin F.levels, if F.admits i x u then (1:ℝ) else 0

def sectionAt (u : ℤ) (i : Fin F.levels) := (square F.outer).filter (fun x => F.admits i x u)

def Short (F : Tube) (x : Point) := F.inner ≤ (x.1:ℝ) ∧ size x ≤ F.outer

theorem Short.pos {F : Tube} (hx : F.Short x) : 0 < x.1 :=
  Int.cast_pos.mp (F.inner_pos.trans_le hx.1)

theorem Short.mem {F : Tube} (hx : F.Short x) : x ∈ square F.outer :=
  size_le.mp hx.2

theorem section_short (i : Fin F.levels) (h : x ∈ F.sectionAt u i) : F.Short x := by
  obtain ⟨h₁,h₂,_⟩ := F.confines x u i (mem_filter.mp h).2
  exact ⟨h₁,h₂⟩

theorem score_nonneg (x : Point) (u : ℤ) : 0 ≤ F.score x u :=
  expect_nonneg (fun _ _ => by split <;> simp)

theorem score_le (x : Point) (u : ℤ) : F.score x u ≤ 1 :=
  (expect_le_expect (g := fun _ => (1:ℝ)) (fun _ _ => by split <;> simp)).trans_eq
    (Fintype.expect_const _)

theorem score_support (he : F.score x u ≠ 0) : F.Short x ∧ u ∈ Plane.axis F.width := by
  by_contra hn
  apply he
  have hh (i : Fin F.levels) : ¬ F.admits i x u := by
    intro hi
    obtain ⟨h₁,h₂,h₃⟩ := F.confines x u i hi
    exact hn ⟨⟨h₁,h₂⟩,mem_axis.mpr h₃⟩
  simp [score,hh]

theorem monotone {i j : Fin F.levels} (hi : F.admits i x u) (hj : i ≤ j) :
    F.admits j x u :=
  ⟨hi.1,fun b hb => (hi.2 b hb).trans_le (by exact_mod_cast (show i.val ≤ j.val from hj))⟩

theorem score_actual (hw : det x w = F.det0) (hc : inRegion F.gates x w) :
    F.score x w.1 = 1 := by
  have hi : F.admits 0 x w.1 := (check_exact hw).mpr hc
  have hh (i : Fin F.levels) : F.admits i x w.1 := F.monotone hi (Fin.zero_le i)
  simp [score,hh]

end Tube

end
end
end Collisions.Determinant
