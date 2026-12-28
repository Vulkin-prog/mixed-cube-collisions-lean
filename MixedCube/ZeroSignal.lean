module

public import MixedCube.OneCoordinate
public import MixedCube.PrimitiveSurvey
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Removing the redundant part of the denominator -/

namespace Collisions.Zero
open Finset Real Filter Complements Plane Columns Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable {q g e : ℕ} {u v w l α β γ : Point} {D₀ : ℤ}


def raw (m : ℕ) [NeZero m] (β x y : Point) :=
  if ((dot β x:ℤ):ZMod m) = 0 then ZMod.stdAddChar ((dot β y:ℤ):ZMod m) else 0

theorem same_value [NeZero d] (hx : primitive x) (hv : dot (red d v) (red d x) = 0)
    (hy : det x y = D₀) {a : Residue d} (ha : det (red d x) a = D₀) :
    dot (red d v) a = dot (red d v) (red d y) := by
  obtain ⟨z,hz,rfl⟩ := residue_lift hx ha
  have h₁ : liftAt x y D₀ 1 y := ⟨hy,Int.ModEq.refl _,Int.ModEq.refl _⟩
  have h₂ : liftAt x y D₀ 1 z := ⟨hz,Int.modEq_one,Int.modEq_one⟩
  obtain ⟨j,rfl⟩ := lift_progression hx h₁ h₂
  rw [red_shift,dot_add]
  have hw : dot (red d v) ((j:ZMod d) • red d x) = (j:ZMod d)*dot (red d v) (red d x) := by
    simp [dot];ring
  rw [one_mul,hw,hv,mul_zero,add_zero]

def PrimitiveAxis.band (B : PrimitiveAxis m β) (D₀ : ℤ) : Band B.d B.row where
  value a := if dot (red B.d B.row) a = 0 then
    ZMod.stdAddChar ((B.k:ZMod B.d)*dot (red B.d B.row) (completeRule D₀ 0 a)) else 0
  unit a := by split <;> simp [AddChar.norm_apply]
  support _ he := by_contra (fun hn => he (ite_eq_right hn))

theorem PrimitiveAxis.band_eq [NeZero m] (B : PrimitiveAxis m β)
    (hx : primitive x) (hy : det x y = D₀) :
    (B.band D₀).value (red B.d x) = raw m β x y := by
  rw [raw]
  simp only [B.test,B.phase]
  simp only [band,← red_dot]
  split
  · next hh => rw [same_value hx hh hy (rule_det D₀ 0 hx)]
  · rfl

end
end
end Collisions.Zero
