module

public import MixedCube.GradeCount
public import MixedCube.OffsetGap
public import MixedCube.BranchBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Dyads and arithmetic tests for a single parameter -/

namespace Collisions.Column
open Finset Real Filter Complements Plane Rows Amplification Plane.Columns
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology

variable {ι κ μ : Type*} {S : Finset ι} {f : ι → κ} {g : ι → μ}
  {a b c d p q r s t u v w i j k l m n x y z : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ : ℝ} {e o : ℕ}

variable {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
    {s₁ s₂ t₁ t₂ u₁ u₂ n₁ n₂ : ℤ}

variable {A₁ A₂ Z₁ Z₂ : Point} {h h₁ h₂ : ℕ} {P : Finset Point}

def Pattern.offsets (π₁ : Pattern) : Point := (π₁.left.j,π₁.right.j)
def Pattern.shifts (π₁ : Pattern) : Point := (π₁.left.k-π₁.left.j,π₁.right.k-π₁.right.j)
def Pattern.coeff (π₁ : Pattern) : Point := (π₁.right.r,-π₁.left.r)
def Pattern.common (π₁ : Pattern) := Columns.content π₁.ratios

theorem same_rows (hr : π₁.ratios = π₂.ratios) (hj : π₁.offsets = π₂.offsets)
    (hk : π₁.shifts = π₂.shifts) : π₁.first = π₂.first ∧ π₁.last = π₂.last := by
  simp only [Pattern.offsets,Pattern.ratios,Pattern.shifts,Prod.mk.injEq] at hr hj hk
  simp only [Pattern.first,Pattern.last,Arm.row,hr.1,hr.2,hj.1,hj.2,
    show π₁.left.k = π₂.left.k by linarith [hk.1,hj.1],
    show π₁.right.k = π₂.right.k by linarith [hk.2,hj.2],and_self]

theorem same_pattern (hr : π₁.ratios = π₂.ratios) (hj : π₁.offsets = π₂.offsets)
    (hk : π₁.shifts = π₂.shifts) (hl : π₁.ell = π₂.ell)
    (hp : (π₁.g,π₁.code) = (π₂.g,π₂.code)) : π₁ = π₂ := by
  simp only [Pattern.code,Pattern.offsets,Pattern.ratios,Pattern.shifts,
    Prod.mk.injEq] at hr hj hk hp
  exact Pattern.ext hp.1 hl (Arm.ext hp.2.1 hr.1 hj.1 (by linarith [hk.1,hj.1]))
    (Arm.ext hp.2.2 hr.2 hj.2 (by linarith [hk.2,hj.2]))

structure Scales (K G L R J : ℝ) : Prop where
  const : 1 ≤ K
  small : 1 ≤ G
  primes : 1 ≤ L
  ratios : 1 ≤ R
  step : 1 ≤ J

def volume (G R J : ℝ) := G*R^2*J^2*(1+J/R)

structure Boxed (K G L R J : ℝ) (d : ℤ) (π₁ : Pattern) : Prop where
  dyad : Dyadic R π₁.ratios
  common : (π₁.common:ℤ) ∣ d
  height : (π₁.common:ℝ) ≤ K*L
  divisor : |(π₁.g:ℝ)| ≤ K*G
  middle : |(π₁.ell:ℝ)| ≤ K*L
  left : |(π₁.left.p:ℝ)| ≤ K*L
  right : |(π₁.right.p:ℝ)| ≤ K*L
  minor : π₁.minor = π₁.ell*d
  offset : |(π₁.left.j:ℝ)| ≤ K*(R+J)
  shift₁ : |(π₁.shifts.1:ℝ)| ≤ K*J
  shift₂ : |(π₁.shifts.2:ℝ)| ≤ K*J

def CompactRow (Y : ℝ) (A : Point) :=
  A ≠ 0 ∧ |(A.1:ℝ)| ≤ Y^5 ∧ |(A.2:ℝ)| ≤ Y^5

def CompactRows (Y : ℝ) (π₁ : Pattern) :=
  CompactRow Y π₁.coeff ∧ CompactRow Y π₁.first ∧ CompactRow Y π₁.last

def Accepts (π₁ : Pattern) (Z : Point) :=
  π₁.ell ∣ dot π₁.coeff Z ∧ π₁.left.p ∣ dot π₁.first Z ∧ π₁.right.p ∣ dot π₁.last Z

def Active (c d : ℤ) (X : Point) (π₁ : Pattern) :=
  d ∣ c*det π₁.ratios X ∧ Accepts π₁ (c • X)

theorem ways_abs (f : ι → ℤ) (hu : 1 ≤ U) (hf : ∀ i ∈ S, |(f i:ℝ)| ≤ U) :
    Ways S f (3*U) := ways f (axis_size hu) fun i hi => mem_axis.mpr (hf i hi)

end
end
end Collisions.Column
