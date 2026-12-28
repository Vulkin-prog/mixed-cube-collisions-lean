module

public import MixedCube.MultiplyTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Finite rearrangements of the product tests -/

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

variable {P P' : Test} {v₀ : ℕ → ℕ} {u₀ : ι → ℕ}


variable {P₁ P₂ P₃ : Test} {L₁ L₂ : ι → Test} {z₀ : ℂ}

theorem combine_assoc (P R S : Test) : combine (combine P R) S = combine P (combine R S) := by
  ext g
  simp only [combine_apply,mul_assoc]

theorem combine_onSet_comm (P : Test) (I : Finset ℕ) (u : ℕ → ℂ) :
    combine (onSet I u) P = combine P (onSet I u) := by
  ext g
  rw [combine_apply,combine_apply,onSet_apply]
  have he : (fun m => onSet I u (fun n => g (m*n))) =
      ∑ n ∈ I, u n • (fun m => g (n*m)) := by
    funext m
    simp only [onSet_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm m]
  rw [he,map_sum]
  exact sum_congr rfl fun n _ => (map_smul P (u n) _).symm

theorem swap_onSet (P R : Test) (I : Finset ℕ) (u : ℕ → ℂ) :
    combine (onSet I u) (combine P R) = combine P (combine (onSet I u) R) := by
  rw [← combine_assoc,combine_onSet_comm,combine_assoc]

theorem combine_sum_left (s : Finset ι) (D : ι → Test) (P : Test) :
    combine (∑ i ∈ s, D i) P = ∑ i ∈ s, combine (D i) P := by
  ext g
  simp only [combine_apply,LinearMap.sum_apply]

theorem combine_sum_right (s : Finset ι) (D : ι → Test) (P : Test) :
    combine P (∑ i ∈ s, D i) = ∑ i ∈ s, combine P (D i) := by
  ext g
  simp only [combine_apply,LinearMap.sum_apply]
  rw [← map_sum]
  exact congrArg P (funext fun m => by rw [Finset.sum_apply])

theorem combine_smul_left (P R : Test) (z : ℂ) :
    combine (z • P) R = z • combine P R := rfl

theorem combine_smul_right (P R : Test) (z : ℂ) :
    combine P (z • R) = z • combine P R := by
  ext g
  exact map_smul P z (fun m => R (fun n => g (m*n)))

def atOne : Test := onSet {1} 1

@[simp] theorem atOne_apply (g : ℕ → ℂ) : atOne g = g 1 := by simp [atOne,onSet_apply]

@[simp] theorem combine_one (P : Test) : combine P atOne = P := by
  ext g
  simp only [combine_apply,atOne_apply,mul_one]

@[simp] theorem one_combine (P : Test) : combine atOne P = P := by
  ext g
  simp only [combine_apply,atOne_apply,one_mul]

theorem onSet_congr (h : ∀ i ∈ I, F i = G i) : onSet I F = onSet I G := by
  ext g
  exact sum_congr rfl fun i hi => by rw [h i hi]

theorem onSet_extend (h : I ⊆ J) (F : ℕ → ℂ) :
    onSet I F = onSet J (fun n => if n ∈ I then F n else 0) := by
  ext g
  simp only [onSet_apply,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr h]

end
end
end Collisions.Progressions
