module

public import MixedCube.CenteredRead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Every product of two linear forms splits into three pure squares -/

namespace Collisions.Zero
open Finset Real Filter Complements Plane Columns Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}


structure Triple where
  u : Point
  v : Point
  w : Point
  uv : det u v ≠ 0
  uw : det u w ≠ 0
  vw : det v w ≠ 0

def lin (u x : Point) : ℝ := (dot u x:ℤ)

def powers (E : Triple) (A : ℝ × ℝ × ℝ) (x : Point) : ℝ :=
  A.1*(lin E.u x)^2 + A.2.1*(lin E.v x)^2 + A.2.2*(lin E.w x)^2

def Split (E : Triple) (P : Point → ℝ) :=
  ∃ (A : ℝ × ℝ × ℝ) (t : ℝ × ℝ) (c : ℝ), ∀ x,
    P x = powers E A x + dot t (realPt x) + c

variable {E : Triple} {P Q : Point → ℝ} {F G : Point → ℂ} {s : Finset Point}


theorem Split.linear (E : Triple) (u : Point) : Split E (lin u) := by
  refine ⟨0,realPt u,0,fun x => ?_⟩
  simp [lin,powers,dot,realPt]

theorem Split.const (E : Triple) (c : ℝ) : Split E (fun _ => c) :=
  ⟨0,0,c,fun _ => by simp [powers,dot]⟩

theorem Split.smul (hp : Split E P) (r : ℝ) : Split E (fun x => r*P x) := by
  obtain ⟨A,t,c,he⟩ := hp
  refine ⟨r • A,r • t,r*c,fun x => ?_⟩
  simp only [he,powers,dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem Split.add (hp : Split E P) (hq : Split E Q) : Split E (fun x => P x + Q x) := by
  obtain ⟨A,t,c,he⟩ := hp
  obtain ⟨A',t',c',he'⟩ := hq
  refine ⟨A+A',t+t',c+c',fun x => ?_⟩
  simp only [he,he',powers,dot,Prod.fst_add,Prod.snd_add]
  ring

theorem det_real {u v : Point} (h : det u v ≠ 0) : det (realPt u) (realPt v) ≠ 0 := by
  unfold det realPt
  dsimp
  unfold det at h
  exact_mod_cast h

theorem lin_split (E : Triple) (u x : Point) :
    lin u x = det (realPt u) (realPt E.v) / det (realPt E.u) (realPt E.v) * lin E.u x +
      det (realPt E.u) (realPt u) / det (realPt E.u) (realPt E.v) * lin E.v x := by
  simpa [dot,lin,realPt] using split_twist (det_real E.uv) (realPt u) (realPt x)

theorem split_identity (a b c d e f : ℝ) (he : e ≠ 0) (hf : f ≠ 0) :
    ∃ r s t : ℝ, ∀ x y : ℝ, (a*x+b*y)*(c*x+d*y) = r*x^2+s*y^2+t*(e*x+f*y)^2 := by
  let t := (a*d+b*c)/(2*e*f)
  refine ⟨a*c-t*e^2,b*d-t*f^2,t,fun x y => ?_⟩
  unfold t
  field_simp
  ring

theorem Split.product (E : Triple) (z z' : Point) : Split E (fun x => lin z x * lin z' x) := by
  let a (u : Point) := det (realPt u) (realPt E.v) / det (realPt E.u) (realPt E.v)
  let b (u : Point) := det (realPt E.u) (realPt u) / det (realPt E.u) (realPt E.v)
  have he : a E.w ≠ 0 := div_ne_zero (by rw [det_swap];exact neg_ne_zero.mpr (det_real E.vw))
    (det_real E.uv)
  have hf : b E.w ≠ 0 := div_ne_zero (det_real E.uw) (det_real E.uv)
  obtain ⟨r,s,t,h⟩ := split_identity (a z) (b z) (a z') (b z') _ _ he hf
  refine ⟨(r,s,t),0,0,fun x => ?_⟩
  change lin z x * lin z' x = _ + dot (0 : ℝ × ℝ) _ + 0
  have hz : dot (0 : ℝ × ℝ) (realPt x) = 0 := by simp [dot]
  rw [powers,hz,add_zero,add_zero,lin_split E z,lin_split E z',lin_split E E.w]
  exact h (lin E.u x) (lin E.v x)

end
end
end Collisions.Zero
