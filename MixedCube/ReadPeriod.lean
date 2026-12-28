module

public import MixedCube.SparsePeriod
public import KloostermanComplements.LocalRule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A unimodular reading of the fourth integer argument -/

namespace Collisions.Zero
open Finset Real Filter Complements Plane Columns Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable {q g e : ℕ} {u v w l α β γ : Point} {D₀ : ℤ}


structure Reader (u : Point) where
  row : Point
  aux : Point
  g : ℕ
  hg : 0 < g
  hu : u = (g:ℤ) • row
  basis : det row aux = 1

def reader (hu : u ≠ 0) : Reader u :=
  let v := (strip_row u).choose
  let hv : primitive v := (strip_row u).choose_spec.1
  ⟨v,(hv.complete 1).choose,content u,content_pos hu,
    (strip_row u).choose_spec.2.symm,(hv.complete 1).choose_spec⟩

namespace Reader
variable (C : Reader u)

def decode (t : ℤ) (i : ZMod d) : Residue d :=
  let z := ((t/(C.g:ℤ):ℤ):ZMod d)
  (z*C.aux.2 - i*C.row.2, i*C.row.1 - z*C.aux.1)

theorem read (x : Point) :
    C.decode (dot u x) ((dot C.aux x:ℤ):ZMod d) = red d x := by
  have he : dot u x = (C.g:ℤ)*dot C.row x :=
    (congrArg (fun z => dot z x) C.hu).trans (dot_scale_row ..)
  have hg : (C.g:ℤ) ≠ 0 := by have := C.hg;positivity
  have hc : det (red d C.row) (red d C.aux) = 1 := by rw [red_det,C.basis,Int.cast_one]
  rw [decode,he,Int.mul_ediv_cancel_left _ hg,← red_dot,← red_dot]
  simp only [dot,det,red] at hc ⊢
  apply Prod.ext
  · dsimp;linear_combination (x.1:ZMod d)*hc
  · dsimp;linear_combination (x.2:ZMod d)*hc

theorem affine (v : Point) (t : ℤ) (i j : ZMod d) :
    dot (red d v) (C.decode t i) - dot (red d v) (C.decode t j) =
      ((det C.row v:ℤ):ZMod d)*(i-j) := by
  rw [← red_det]
  simp only [dot,decode,red,det];ring

theorem support [NeZero d] (v : Point) (t : ℤ) (s : Finset (ZMod d))
    (h : ∀ i ∈ s, dot (red d v) (C.decode t i) = 0) :
    s.card ≤ spacing d C.row v := by
  refine modular_ambiguity _ (fun i hi j hj => ?_)
  rw [← C.affine v t,h i hi,h j hj,sub_zero]

theorem divides (hv : primitive v) (he : dot (red d v) (red d x) = 0) :
    (spacing d C.row v:ℤ) ∣ dot u x := by
  have h := hit_spacing (u := C.row) hv ((red_dot d v x).symm.trans he)
  have hd : dot u x = (C.g:ℤ)*dot C.row x :=
    (congrArg (fun z => dot z x) C.hu).trans (dot_scale_row ..)
  rw [hd];exact dvd_mul_of_dvd_right h _

end Reader

end
end
end Collisions.Zero
