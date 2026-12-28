module

public import MixedCube.OpeningDensity
public import MixedCube.QuadraticReturn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Simultaneous real lifts along an affine row -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {M N R T D w α ν ζ b : ℝ} {S : Finset ℤ}
  {E A : Finset Edge} {r s t l m : ℤ} {e k : Edge} {f g : ℤ → ℝ}

def center (x : ℝ) : ℝ := x-round x

theorem center_le {x ε : ℝ} (h : Near x ε) : |center x| ≤ ε := near_iff.mp h

theorem center_eq {x y : ℝ} (h : Near (x-y) 0) (hy : |y| < 1/2) : center x = y := by
  obtain ⟨k,hk⟩ := h
  have he := sub_eq_zero.mp (abs_nonpos_iff.mp hk)
  have hr : round x = k := round_eq_iff.mpr (by
    obtain ⟨h1,h2⟩ := abs_lt.mp hy
    exact ⟨by linarith,by linarith⟩)
  rw [center,hr]
  linarith

theorem center_shift (x : ℝ) : Near (x-center x) 0 := by
  rw [center,sub_sub_cancel]
  exact Near.int _

/-- The subtracted linear error agrees with one affine function on the
entire fibre. The level number is a single integer chosen at any one hit. -/
theorem affine_lift {u v H K : ℝ} (hh : 1 ≤ H) (hk : 12 ≤ K)
    (hw : 4096*H*w ≤ K) (hs : K ≤ S.card)
    (he : ∀ i ∈ S, Hits H u v w i) :
    ∃ a c : ℝ, ∀ i ∈ S, center (u*i+v) = a*i+c := by
  obtain ⟨q,p,hq,_,_,_,hl⟩ := Recurrence.linear_test hh hk hw hs he
  obtain ⟨j,hj⟩ := card_pos.mp (by exact_mod_cast (show 0 < K by linarith).trans_le hs)
  refine ⟨u-p/q,v+(level u v p q j:ℝ)/q,?_⟩
  intro i hi
  rw [← (hl i hi j hj).2,level,center]
  push_cast
  field_simp
  ring

def TestEdges (N b : ℝ) (f g : ℤ → ℝ) (E : Finset Edge) : Prop :=
  ∀ e ∈ E, Near (((e.2:ℝ)-e.1)*(g e.2-f e.1)-b) (4/N)

def label (f g : ℤ → ℝ) (r m : ℤ) := g (r+m)-f r
def slope (f : ℤ → ℝ) (r t : ℤ) := f r-f (r+t)

theorem TestEdges.at_zero (a : TestEdges N b f g E) (he : (r,r+m) ∈ E) :
    Near (m*label f g r m-b) (4/N) := by
  simpa only [label,Int.cast_add,add_sub_cancel_left] using a _ he

theorem TestEdges.at_offset (a : TestEdges N b f g E) (he : (r+t,r+m) ∈ E) :
    Near (((m:ℝ)-t)*(label f g r m+slope f r t)-b) (4/N) := by
  exact (a _ he).change (by simp only [Int.cast_add,label,slope];ring) le_rfl

theorem TestEdges.pair (a : TestEdges N b f g E) (he : (r,r+m) ∈ E)
    (ht : (r+t,r+m) ∈ E) :
    Near (t*label f g r m-((m:ℝ)-t)*slope f r t) (8/N) :=
  ((a.at_zero he).sub (a.at_offset ht)).change (by ring) (le_of_eq (by ring))

structure Pair (M N b Δ : ℝ) (t : ℤ) (y : ℤ → ℝ) (S : Finset ℤ) : Prop where
  loc : ∀ i ∈ S, M < (i:ℝ) ∧ (i:ℝ) ≤ 2*M
  main : ∀ i ∈ S, Near (i*y i-b) (4/N)
  line : ∀ i ∈ S, Near (t*y i-((i:ℝ)-t)*Δ) (8/N)

theorem support_pair (h : Scale M N R T) (geo : Geometry M E) (a : TestEdges N b f g E)
    (ha : A ⊆ useful M R T E) (k : Edge) :
    Pair M N b (slope f k.1 k.2) k.2 (label f g k.1) (support E A k) := by
  have hh (i : ℤ) (hi : i ∈ support E A k) :
      (k.1,k.1+i) ∈ E ∧ (k.1+k.2,k.1+i) ∈ E := by
    obtain ⟨hi,hk⟩ := mem_support.mp hi
    have hu := (useful_key h geo (ha hi)).2.2
    rw [hk] at hu
    exact ⟨(mem_filter.mp (ha hi)).1,hu⟩
  refine ⟨fun i hi => ?_,fun i hi => a.at_zero (hh i hi).1,
    fun i hi => a.pair (hh i hi).1 (hh i hi).2⟩
  simpa only [Int.cast_add,add_sub_cancel_left] using geo.size _ (hh i hi).1

end
end
end Collisions.Graph
