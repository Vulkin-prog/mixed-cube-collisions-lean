module

public import MixedCube.ColumnChoices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The ten integer parameters and their ordered pair of rows -/

namespace Collisions.Column
open Finset Real Filter Complements Plane Rows Amplification
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology

variable {ι κ μ : Type*} {S : Finset ι} {f : ι → κ} {g : ι → μ}
  {a b c d p q r s t u v w i j k l m n x y z : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ : ℝ} {e h o : ℕ}

@[ext] structure Arm where
  p : ℤ
  r : ℤ
  j : ℤ
  k : ℤ
deriving DecidableEq

@[ext] structure Pattern where
  g : ℤ
  ell : ℤ
  left : Arm
  right : Arm
deriving DecidableEq

variable {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
    {s₁ s₂ t₁ t₂ u₁ u₂ n₁ n₂ : ℤ}


def Arm.row (v w : Arm) : Point := (v.k*w.r-v.r*w.j, v.r*(v.j-v.k))

def Pattern.first (π₁ : Pattern) := π₁.left.row π₁.right

def Pattern.last (π₁ : Pattern) : Point :=
  ((π₁.right.k-π₁.right.j)*π₁.right.r,π₁.left.j*π₁.right.r-π₁.right.k*π₁.left.r)

def Pattern.minor (π₁ : Pattern) :=
  π₁.left.j*π₁.right.r-π₁.right.j*π₁.left.r

def Pattern.cross (π₁ : Pattern) (Z : Point) :=
  π₁.right.r*Z.1-π₁.left.r*Z.2

def Pattern.code (π₁ : Pattern) := (π₁.left.p,π₁.right.p)
def Pattern.ratios (π₁ : Pattern) := (π₁.left.r,π₁.right.r)

theorem last_swap (π₁ : Pattern) :
    π₁.right.row π₁.left = (-(π₁.last.2),-(π₁.last.1)) := by
  simp only [Arm.row,Pattern.last,Prod.mk.injEq]
  constructor <;> ring

theorem last_dot (π₁ : Pattern) (Z : Point) :
    dot (π₁.right.row π₁.left) Z.swap = - dot π₁.last Z := by
  rw [last_swap]
  simp only [dot,Prod.fst_swap,Prod.snd_swap]
  ring

theorem last_parallel (h : parallel π₁.last π₂.last) :
    parallel (π₁.right.row π₁.left) (π₂.right.row π₂.left) := by
  rw [last_swap,last_swap]
  simp only [parallel,det] at h ⊢
  linear_combination -h

theorem row_det (π₁ : Pattern) : det π₁.first π₁.last =
    π₁.minor * (π₁.left.k*π₁.right.r-π₁.right.k*π₁.left.r) := by
  simp only [det,Pattern.first,Pattern.last,Arm.row,Pattern.minor]
  ring

theorem row_eval (π₁ : Pattern) (Z : Point) (ht : π₁.cross Z = π₁.minor*t) :
    dot π₁.first Z = π₁.minor * (Z.1+(π₁.left.k-π₁.left.j)*t) ∧
    dot π₁.last Z = π₁.minor * (Z.2+(π₁.right.k-π₁.right.j)*t) := by
  simp only [dot,Pattern.first,Arm.row,Pattern.last,Pattern.minor,Pattern.cross] at ht ⊢
  constructor
  · linear_combination (π₁.left.k-π₁.left.j)*ht
  · linear_combination (π₁.right.k-π₁.right.j)*ht

end
end
end Collisions.Column
