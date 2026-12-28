module

public import MixedCube.MeetingCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The complete arc estimate before choosing the density -/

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


theorem step_bound (h : Graph.Scale M N R T) (hp : Labels.Limits M N R T p)
    (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p) (c : ℝ) (v : ℤ) :
    M/2*(crowded M N H ξ v c).card ≤
      p*(M^2/R) + 24*T^14*R*∑ y, ((twins M H ξ v y).card:ℝ) := by
  refine le_trans (graph_total (by linarith [h.long,h.density] : 2 ≤ M) H ξ N c v)
    ((sum_le_sum (fun y _ => graph_charge h hp H ξ c v y)).trans_eq ?_)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,ZMod.card,← mul_sum]

theorem crowded_max (hm : 1 ≤ M) (H : Finset (ZMod p)) (ξ : ZMod p → ZMod p)
    (c N : ℝ) (v : ℤ) : ((crowded M N H ξ v c).card:ℝ) ≤ 2*M*p := by
  have hh : (crowded M N H ξ v c).card ≤ (dyad M ×ˢ (univ : Finset (ZMod p))).card :=
    card_le_card ((filter_subset _ _).trans (filter_subset _ _))
  rw [card_product,card_univ,ZMod.card] at hh
  refine (Nat.cast_le.mpr hh).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (dyad_bound hm) (by positivity)

theorem step_cost (h : Graph.Scale M N R T) (hp : Labels.Limits M N R T p)
    (hl : 16*M*N < p) (hs : Sparse H ξ V) (c : ℤ → ℝ) :
    M/2 * arcTotal M N H ξ c ≤
      3*N*(p*(M^2/R)) + 24*T^14*R*(p*V*(24*M*T)) + M/2*(2*M*p) := by
  have hm := h.mp
  have ht := h.tp
  have hr := h.rp
  have hz : (0:ℤ) ∈ Plane.axis N := Plane.mem_axis.mpr (by simpa using h.np.le)
  rw [arcTotal,← sum_erase_add _ _ hz,mul_add,mul_sum]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (crowded_max h.m1 H ξ (c 0) N 0)
    (by positivity))
  refine (sum_le_sum (fun v _ => step_bound h hp H ξ (c v) v)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_le_card (erase_subset _ _))).trans (Plane.axis_size h.n1))
    (by positivity)) (mul_le_mul_of_nonneg_left (meeting_cost h hl hs) (by positivity))

end
end
end Collisions.Cube
