module

public import MixedCube.LiftBlock
public import KloostermanComplements.ReciprocalTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Uniform exceptional-modulus count by summing square divisors -/

namespace Collisions.Progressions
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

variable {ι κ : Type*} {p q c d b₀ l₀ m₀ n₀ t₀ j k l r i w z f m n h D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ : ℝ} {a b e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {F₀ G₀ : ZMod p → ℂ} {s : Finset ι} {v₁ v₂ : ι → ℂ}

open Complements.Central
variable {b₁ d₁ t x₀ a₀ e₀ : ℕ} {x y : ℝ} {S₀ : Finset ℤ}
    {f₁ f₂ : ℕ → ℂ} {χ₁ χ₂ : DC d} {ψ₁ ψ₂ : DC m}

theorem large_squares (hq : 0 ≤ Q) (hv : 0 < V) :
    (((box Q).filter fun q => ¬Thin V q).card:ℝ) ≤ 4*Q/V := by
  let L := Ico (⌊V⌋₊+1) (⌊2*Q⌋₊+1)
  let A (j : ℕ) := (box Q).filter fun q => j^2 ∣ q
  have ha (j : ℕ) (hj : j ∈ L) :
      ((A j).card:ℝ) ≤ 2*Q*(1/(j:ℝ)^2) := by
    have hp : 0 < j := lt_of_lt_of_le (Nat.succ_pos _) (mem_Ico.mp hj).1
    have he := FreeNumerator.multiples_bound (fun q (hq' : q ∈ box Q) =>
      ⟨in_box hq',((inside hq).mp hq').2⟩) (by positivity) (pow_pos hp 2)
    rw [mul_one_div,le_div_iff₀ (by positivity),mul_comm]
    push_cast at he
    exact he
  have hb : ((box Q).filter fun q => ¬ Thin V q) ⊆ L.biUnion A := by
    intro q h
    obtain ⟨hm,h⟩ := mem_filter.mp h
    unfold Thin at h
    push Not at h
    obtain ⟨j,hj,h⟩ := h
    have hl := (Nat.floor_lt hv.le).mpr h
    have hd := Nat.le_of_dvd (in_box hm) ((dvd_pow_self j (by decide : 2 ≠ 0)).trans hj)
    exact mem_biUnion.mpr ⟨j,mem_Ico.mpr ⟨hl,Nat.lt_succ_of_le
      (hd.trans (mem_Ioc.mp hm).2)⟩,mem_filter.mpr ⟨hm,hj⟩⟩
  have he : (((box Q).filter fun q => ¬Thin V q).card:ℝ) ≤ ↑(∑ j ∈ L, (A j).card) :=
    Nat.cast_le.mpr ((card_le_card hb).trans card_biUnion_le)
  push_cast at he
  refine he.trans ((sum_le_sum ha).trans ?_)
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (Plane.Columns.reciprocal_tail hv _) (by positivity)).trans_eq
    (by ring)

end
end
end Collisions.Progressions
