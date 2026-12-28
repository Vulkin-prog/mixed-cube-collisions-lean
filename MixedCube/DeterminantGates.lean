module

public import MixedCube.WeightedZero
public import MixedCube.PrimitiveMode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Integral half-spaces on the two determinant columns -/

namespace Collisions.Determinant
open Finset Real Filter Complements Plane Columns Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable {q g e c r₀ : ℕ} {u t s D₀ : ℤ} {T A C K₀ E ρ Z I P : ℝ} {β α w v : Point}


structure Gate where
  left : Point
  right : Point
  level : ℤ

def ordinate (D₀ : ℤ) (x : Point) (u : ℤ) : ℝ := ((D₀:ℝ)+x.2*(u:ℝ))/x.1

def Gate.gap (b : Gate) (D₀ : ℤ) (x : Point) (u : ℤ) :=
  ((dot b.left x:ℤ):ℝ) + (b.right.1:ℝ)*u + (b.right.2:ℝ)*ordinate D₀ x u - b.level

def Gate.levelAt (b : Gate) (x w : Point) := dot b.left x + dot b.right w

def Gate.poly (b : Gate) (D₀ i u : ℤ) (x : Point) : ℤ :=
  dot b.left x*x.1 + (b.right.1*u-b.level-i)*x.1 + (b.right.2*u)*x.2 + b.right.2*D₀

def check (G : Finset Gate) (D₀ i : ℤ) (x : Point) (u : ℤ) :=
  0 < x.1 ∧ ∀ b ∈ G, b.gap D₀ x u < (i:ℝ)

def inRegion (G : Finset Gate) (x w : Point) :=
  0 < x.1 ∧ ∀ b ∈ G, b.levelAt x w < b.level

variable {G : Finset Gate} {b₁ : Gate} {Ω : Finset Point} {ω : Point → Point} {Q : Quad p}


theorem true_height (hx : 0 < x.1) (hw : det x w = D₀) :
    ordinate D₀ x w.1 = w.2 := by
  rw [← hw,ordinate,det]
  push_cast
  field_simp
  ring

theorem Gate.actual (b : Gate) (hx : 0 < x.1) (hw : det x w = D₀) :
    b.gap D₀ x w.1 = (b.levelAt x w:ℝ) - b.level := by
  rw [gap,true_height hx hw,levelAt]
  simp [dot];ring

theorem check_exact (hw : det x w = D₀) :
    check G D₀ 0 x w.1 ↔ inRegion G x w := by
  refine and_congr_right (fun hx => ?_)
  simp only [Gate.actual _ hx hw,Int.cast_zero,sub_lt_zero,Int.cast_lt]

theorem Gate.classify (b : Gate) (hx : 0 < x.1) (D₀ i u : ℤ) :
    b.gap D₀ x u < (i:ℝ) ↔ b.poly D₀ i u x < 0 := by
  have he : (b.gap D₀ x u - i)*x.1 = (b.poly D₀ i u x:ℝ) := by
    unfold gap ordinate poly
    push_cast;field_simp;ring
  rw [← sub_lt_zero,← mul_lt_mul_iff_left₀ (Int.cast_pos (R := ℝ) |>.mpr hx),zero_mul,he]
  exact Int.cast_lt_zero

theorem Gate.separates (b : Gate) (D₀ i u : ℤ) (E : Zero.Triple) :
    Zero.Split E (fun x => (b.poly D₀ i u x:ℝ)) := by
  have hc := (((Zero.Split.product E b.left (1,0)).add
    ((Zero.Split.linear E (1,0)).smul ((b.right.1*u-b.level-i:ℤ):ℝ))).add
    ((Zero.Split.linear E (0,1)).smul ((b.right.2*u:ℤ):ℝ))).add
    (Zero.Split.const E ((b.right.2*D₀:ℤ):ℝ))
  convert hc using 1
  funext x
  simp [Gate.poly,Zero.lin,dot]

end
end
end Collisions.Determinant
