module

public import MixedCube.GraphAverage
public import MixedCube.SmallerScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # An affine majorant for the edge count in terms of actual collisions -/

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


def twins (M : ℝ) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) (v : ℤ) (y : ZMod p) :=
  Labels.offDiag (endpoints M H v y) (lbl ξ y v)

theorem graph_charge (h : Graph.Scale M N R T) (hp : Labels.Limits M N R T p)
    (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) (c : ℝ) (v : ℤ) (y : ZMod p) :
    ((graph M N H ξ v c y).card:ℝ) ≤
      M^2/R + (24*T^14*R)*(twins M H ξ v y).card := by
  have ht := h.tp
  have hr := h.rp
  by_cases hh : ((graph M N H ξ v c y).card:ℝ) ≤ M^2/R
  · exact hh.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨A,ha,har,hE,hc⟩ :=
    local_density h.mp hr (lt_of_not_ge hh) (graph_max h.m1 H ξ N c v y) h.density
  have hs := scale_down h ha har
  have hx : M^2/(T^14*A^2) ≤ (twins M H ξ v y).card :=
    Labels.finite_labels hs (limits_down hs hp) (graph_geometry h.m1)
      hE (graph_test h.np) (graph_box h.m1) graph_grid (fun _ he => (witness he).2.2.1)
  apply le_add_of_nonneg_of_le (by positivity)
  have := hs.rp
  refine hc.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hx (by positivity)))
  calc
    _ = 24*T^14*A*(M^2/(T^14*A^2)) := by field_simp
    _ ≤ _ := by gcongr

end
end
end Collisions.Cube
