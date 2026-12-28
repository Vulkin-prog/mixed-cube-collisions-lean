module

public import MixedCube.FreeClass
public import FreeNumerator.Logs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Total mass of an interval Fourier kernel at an arbitrary real shift -/

namespace Collisions.Projection
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto denom den_pos den_dvd ray ch recPhase l2 Ksum
  freeMax highSet)
open FreeNumerator.Conduct (pool mem_pool project coef mem_pos complete chiDelta zeta)
open DirichletCharacter

variable {ι κ : Type*} {p q c d j k l r i w z f m n h D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ : ℝ} {a b e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {F₀ G₀ : ZMod p → ℂ} {s : Finset ι} {v₁ v₂ : ι → ℂ}

open FreeNumerator.Bands
open FreeNumerator (waveWeight)

theorem weight_sum (hx : Logs X Z) (hq : 0 < q) (hb : (q:ℝ) ≤ 2*X)
    (hj : Segment M J) (ξ : ℝ) :
    ∑ k ∈ range q, ‖waveWeight q ξ J k‖ ≤ (J.card:ℝ)/q + 2*Z := by
  rw [split_bands hq hb ξ]
  refine add_le_add ?_ ?_
  · refine (sum_le_sum (fun k _ => FreeNumerator.weight_card hq le_rfl ξ k)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_of_le_one_left (by positivity)
      (by exact_mod_cast central_card (Subset.refl (range q)) ξ)
  calc
    _ ≤ ∑ _ ∈ labels (2*X), (1:ℝ) := by
      refine sum_le_sum fun r _ => ?_
      refine (sum_le_sum fun k hk => strip_weight hq hj hk).trans ?_
      rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv]
      exact div_le_one_of_le₀ (Nat.cast_le.mpr (strip_card (Subset.refl _) ξ r)) (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one,labels,card_product,card_univ,Fintype.card_bool,
        Nat.cast_mul,Nat.cast_ofNat,mul_comm]
      exact mul_le_mul_of_nonneg_left hx.lengths (by norm_num)

end
end
end Collisions.Projection
