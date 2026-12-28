module

public import MixedCube.SecondCount
public import MixedCube.Seed
public import KloostermanComplements.WeightedKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Bound all level sets when just one pole is isolated -/

namespace Collisions.Axes
open Finset Real Filter Complements Plane Rectangles Sampling.Cubes Sampling.Poles
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

open Polynomial

variable [Field K] [Fintype K] [Fintype ι] [DecidableEq ι]

def levelPoly (t c : ι → K) (z : K) :=
  numerator t c - C z * ∏ j, (Polynomial.X + C (t j))

omit [Fintype K] in
theorem level_degree (t c : ι → K) (z : K) :
    (levelPoly t c z).natDegree ≤ Fintype.card ι := by
  refine natDegree_sub_le .. |>.trans (max_le
    ((numerator_degree _ _).trans (Nat.sub_le ..)) ?_)
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add]
  exact (natDegree_prod_le ..).trans (by simp)

omit [Fintype K] in
theorem level_ne {t c : ι → K} {i : ι} (hc : c i ≠ 0)
    (ht : ∀ j, j ≠ i → t j ≠ t i) (z : K) : levelPoly t c z ≠ 0 := by
  have hn : (levelPoly t c z).eval (-t i) ≠ 0 := by
    rw [levelPoly,eval_sub,eval_mul,eval_prod,prod_eq_zero (mem_univ i)
      (by simp),mul_zero,sub_zero,numerator,eval_finsetSum,sum_eq_single i]
    · rw [eval_mul,eval_C,eval_prod]
      refine mul_ne_zero hc (prod_ne_zero_iff.mpr fun j hj => ?_)
      rw [eval_add,eval_X,eval_C,Ne,neg_add_eq_zero]
      exact fun he => ht j (mem_erase.mp hj).1 he.symm
    · intro j _ hj
      rw [eval_mul,eval_prod,prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj,mem_univ _⟩),
        mul_zero]
      simp
    · simp
  intro he
  simp [he] at hn

omit [Fintype K] in
theorem level_count {t c : ι → K} {i : ι} (hc : c i ≠ 0)
    (ht : ∀ j, j ≠ i → t j ≠ t i) (z : K) (s : Finset K)
    (hs : ∀ x ∈ s, (∀ j, x+t j ≠ 0) ∧ (∑ j, c j*(x+t j)⁻¹) = z) :
    s.card ≤ Fintype.card ι := by
  refine le_trans (card_le_degree_of_subset_roots (p := levelPoly t c z) ?_) (level_degree ..)
  intro x hx
  obtain ⟨h,h'⟩ := hs x hx
  rw [mem_roots (level_ne hc ht z),IsRoot,levelPoly,eval_sub,numerator_eval t c h,h',
    eval_mul,eval_C,eval_prod]
  simp

end
end
end Collisions.Axes
