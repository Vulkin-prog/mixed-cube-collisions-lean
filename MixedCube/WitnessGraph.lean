module

public import MixedCube.ChosenInsertion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A graph for each translate of a nonzero step -/

namespace Collisions.Cube
open Finset Complements Rows Amplification Sampling.Cubes Spectrum Products Insertion
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate

variable {M N X T V Y Z R A B σ u γ ε η : ℝ} {a b : ℤ → ℂ}
  {m n i j k v r s : ℤ} {S : Finset ℤ}

variable {p : ℕ} [NeZero p] {h y l t x : ZMod p} {F G : ZMod p → ℂ}
  {H : Finset (ZMod p)} {ξ : ZMod p → ZMod p}


def locate (y : ZMod p) (v s : ℤ) := y+(s:ZMod p)*v

def lbl (ξ : ZMod p → ZMod p) (y : ZMod p) (v s : ℤ) :=
  frac (ξ (locate y v s))

def endpoints (M : ℝ) (H : Finset (ZMod p)) (v : ℤ) (y : ZMod p) :=
  (Plane.axis (4*M)).filter fun s => locate y v s ∈ H

def graph (M N : ℝ) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p)
    (v : ℤ) (c : ℝ) (y : ZMod p) :=
  (dyad M ×ˢ Plane.axis (4*M)).filter fun e =>
    (e.2-e.1,locate y v e.1) ∈ crowded M N H ξ v c

variable {c : ℝ} {e : Graph.Edge}

omit [NeZero p] in
theorem shift_loc (y : ZMod p) (r m v : ℤ) :
    locate y v (r+m) = locate y v r + (m:ZMod p)*v := by
  unfold locate; push_cast; ring

omit [NeZero p] in
theorem locate_diff (y : ZMod p) (r s v : ℤ) :
    locate y v r + ((s-r:ℤ):ZMod p)*v = locate y v s := by
  unfold locate; push_cast; ring

theorem witness (he : e ∈ graph M N H ξ v c y) :
    e.1 ∈ dyad M ∧ e.2-e.1 ∈ dyad M ∧ e.2 ∈ endpoints M H v y ∧
      Near (((e.2:ℝ)-e.1)*(lbl ξ y v e.2-lbl ξ y v e.1)-c) (1/N) := by
  obtain ⟨hl,hr⟩ := mem_filter.mp he
  obtain ⟨hs,ht⟩ := mem_product.mp hl
  obtain ⟨hl,hc⟩ := mem_filter.mp hr
  obtain ⟨hu,hv⟩ := mem_filter.mp hl
  refine ⟨hs,(mem_product.mp hu).1,mem_filter.mpr ⟨ht,?_⟩,?_⟩
  · have hh := hv.2
    dsimp only at hh
    rwa [locate_diff] at hh
  · simp only [direction,locate_diff] at hc
    simpa only [Int.cast_sub,lbl] using hc

theorem graph_geometry (hm : 1 ≤ M) :
    Graph.Geometry M (graph M N H ξ v c y) := by
  constructor
  · intro e he
    exact (dyad_abs hm (witness he).1).trans (by linarith)
  · intro e he
    exact Plane.mem_axis.mp (mem_filter.mp (witness he).2.2.1).1
  · intro e he
    simpa only [Int.cast_sub] using mem_dyad.mp (witness he).2.1

theorem graph_test (hn : 0 < N) : Graph.TestEdges N c (lbl ξ y v) (lbl ξ y v) (graph M N H ξ v c y) :=
  fun _ he => (witness he).2.2.2.mono (div_le_div_of_nonneg_right (by norm_num) hn.le)

theorem graph_grid : Pairs.Grid (endpoints M H v y) p (lbl ξ y v) := by
  intro s _
  have := NeZero.pos p
  refine ⟨(ξ (locate y v s)).val,?_⟩
  unfold lbl frac; push_cast;field_simp

omit [NeZero p] in
theorem graph_box (hm : 1 ≤ M) : Pairs.Box M (endpoints M H v y) :=
  ⟨hm,fun _ hi => Plane.mem_axis.mp (mem_filter.mp hi).1⟩

end
end
end Collisions.Cube
