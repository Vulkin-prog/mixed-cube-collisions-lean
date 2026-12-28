module

public import MixedCube.FreeClass
public import KloostermanComplements.TotalResponse
public import FreeNumerator.Logs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Exact cancellation of all low additive denominators -/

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

def coefficient (q : ℕ) (J : Finset ℕ) (F : ℕ → ℂ) (k : ℕ) :=
  (q:ℂ)⁻¹ * ∑ m ∈ J, F m * conj (ray q k m)

theorem line_identity [NeZero q] (hc : c.Coprime q) (D : ℝ) (m n : ℕ) :
    chiDelta D q c (m*n) = (q:ℂ)⁻¹ * ∑ k ∈ range q,
      conj (ray q k m) * (project (univ : Finset (DC q)) (zeta c n) k -
        project (pool (upto D) q) (zeta c n) k) := by
  simp only [mul_sub,sum_sub_distrib,complete hc,FreeNumerator.Conduct.congruence hc,
    FreeNumerator.Conduct.small_conductor]
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne _
  unfold chiDelta
  rw [inv_mul_cancel_left₀ hq,mul_assoc (q:ℂ),inv_mul_cancel_left₀ hq]

theorem fixed_n [NeZero q] (hc : c.Coprime q) (D : ℝ) (n : ℕ) (J : Finset ℕ) (F : ℕ → ℂ) :
    ∑ m ∈ J, F m * chiDelta D q c (m*n) = ∑ k ∈ range q, coefficient q J F k *
      (project (univ : Finset (DC q)) (zeta c n) k - project (pool (upto D) q) (zeta c n) k) := by
  simp only [line_identity hc,coefficient,← mul_assoc,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem projected_lines [NeZero q] (hc : c.Coprime q) (D : ℝ) (I J : Finset ℕ)
    (F G : ℕ → ℂ) :
    (∑ n ∈ I, G n * ∑ m ∈ J, F m * chiDelta D q c (m*n)) =
    ∑ k ∈ highSet D q, coefficient q J F k * remainder q c k D I G := by
  simp only [fixed_n hc,mul_sum]
  rw [sum_comm,FreeNumerator.highSet,sum_filter]
  refine sum_congr rfl fun k _ => ?_
  have he : (∑ n ∈ I, G n * (coefficient q J F k *
      (project (univ : Finset (DC q)) (zeta c n) k - project (pool (upto D) q) (zeta c n) k))) =
      coefficient q J F k * remainder q c k D I G := by
    rw [remainder,line_sum,line_sum,← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  split
  · rfl
  next h => rw [low_line (le_of_not_gt h),mul_zero]

end
end
end Collisions.Projection
