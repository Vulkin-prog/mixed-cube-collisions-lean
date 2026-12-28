module

public import MixedCube.StepCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Bounding all chosen rows without a density decomposition -/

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


theorem numerical_cost (h : Graph.Scale M N R T) (hp : M*N ≤ X)
    (hs : T^15*R^2*V ≤ X) :
    3*N*(X*(M^2/R)) + 24*T^14*R*(X*V*(24*M*T)) + M/2*(2*M*X) ≤
      M/2*(1160*X^2/R) := by
  have hm := h.mp
  have hn := h.np
  have hr := h.rp
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hp
  have hm' : M*R ≤ X :=
    (mul_le_mul_of_nonneg_left (show R ≤ N by linarith [h.long,h.order]) hm.le).trans hp
  calc
    _ = M*X/R*(3*(M*N)+576*(T^15*R^2*V)+M*R) := by field_simp;ring
    _ ≤ M*X/R*(580*X) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

theorem total_charge (h : Graph.Scale M N R T) (hp : Labels.Limits M N R T p)
    (hl : 16*M*N < p) (hv : T^15*R^2*V ≤ p) (hs : Sparse H ξ V) (c : ℤ → ℝ) :
    arcTotal M N H ξ c ≤ 1160*(p:ℝ)^2/R := by
  have hm := h.mp
  have hp' : M*N ≤ p := by linarith [h.budget.scale]
  exact le_of_mul_le_mul_left ((step_cost h hp hl hs c).trans (numerical_cost h hp' hv))
    (by positivity)

theorem sparse_selection (h : Graph.Scale M N (T*Y^4) T)
    (hp : Labels.Limits M N (T*Y^4) T p)
    (hl : 16*M*N < p) (hy : 0 < Y)
    (hf : T^17*Y^10*gowersNorm 2 F^4 ≤ 1) (hF : Fourth F 1)
    (ha : ∀ i ∈ dyad M, ‖a i‖ ≤ 1) (hb : ∀ j ∈ dyad N, ‖b j‖ ≤ 1)
    (hc : Choice (convolution p M N a b) F H ξ Y) :
    selected (convolution p M N a b) F H ξ ≤ p/Y^2 := by
  have hpx : M*N ≤ p := by linarith [h.budget.scale]
  obtain ⟨c,hh⟩ := rows_to_arcs h.m1 h.n1 hpx ha hb hF H ξ
  have hs : T^15*(T*Y^4)^2*((p:ℝ)*Y^2*gowersNorm 2 F^4) ≤ p := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg p)).trans_eq
      (one_mul _))
    ring
  have := h.tp
  apply le_of_sq_le_sq _ (by positivity)
  refine hh.trans ((mul_le_mul_of_nonneg_left (total_charge h hp hl hs (hc.sparse hy) c)
    (by norm_num : (0:ℝ) ≤ 2880)).trans ?_)
  have := NeZero.pos p
  field_simp
  linarith [h.big]

end
end
end Collisions.Cube
