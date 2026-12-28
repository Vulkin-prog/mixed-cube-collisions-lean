module

public import MixedCube.TestBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Products of independent weights as linear tests -/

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

def combine (P R : Test) : Test where
  toFun g := P (fun m => R (fun n => g (m*n)))
  map_add' f g := by
    have he (m : ℕ) : R (fun n => (f+g) (m*n)) =
        R (fun n => f (m*n)) + R (fun n => g (m*n)) :=
      map_add R (fun n => f (m*n)) (fun n => g (m*n))
    simp_rw [he]
    exact map_add P (fun m => R (fun n => f (m*n))) (fun m => R (fun n => g (m*n)))
  map_smul' r f := by
    have he (m : ℕ) : R (fun n => (r • f) (m*n)) = r • R (fun n => f (m*n)) :=
      map_smul R r (fun n => f (m*n))
    simp_rw [he]
    exact map_smul P r (fun m => R (fun n => f (m*n)))

theorem combine_apply (g : ℕ → ℂ) : combine P P' g = P (fun m => P' (fun n => g (m*n))) := rfl

theorem onSet_weight (I : Finset ℕ) (u F : ℕ → ℂ) :
    weighted (onSet I u) F = onSet I (u*F) := by
  ext g
  simp only [weighted_apply,onSet_apply,Pi.mul_apply,mul_assoc]

theorem combine_twist (P R : Test) (χ : DC q) :
    twisted (combine P R) χ = combine (twisted P χ) (twisted R χ) := by
  ext g
  simp only [twisted,weighted_apply,combine_apply,Nat.cast_mul,map_mul]
  refine congrArg P (funext fun m => ?_)
  rw [← smul_eq_mul,← map_smul]
  refine congrArg R (funext fun n => ?_)
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]

def pair (M N : ℝ) (F G : ℕ → ℂ) := combine (onSet (box M) F) (onSet (box N) G)

theorem pair_apply (g : ℕ → ℂ) :
    pair M N F G g = ∑ m ∈ box M, F m * ∑ n ∈ box N, G n * g (m*n) := rfl

def readChar (P : Test) (χ : DC q) := P fun m => χ m

theorem combine_char (P R : Test) (χ : DC q) :
    readChar (combine P R) χ = readChar P χ * readChar R χ := by
  unfold readChar
  rw [combine_apply,mul_comm,← smul_eq_mul,← map_smul]
  refine congrArg P (funext fun m => ?_)
  rw [Pi.smul_apply,smul_eq_mul,mul_comm,← smul_eq_mul,← map_smul]
  refine congrArg R (funext fun n => ?_)
  simp only [Pi.smul_apply,smul_eq_mul,Nat.cast_mul,map_mul]

theorem pair_char (χ : DC q) :
    readChar (pair M N F G) χ = FreeNumerator.Conduct.twistI F (box M) χ *
      FreeNumerator.Conduct.twistI G (box N) χ := by
  rw [pair,combine_char]
  rfl

end
end
end Collisions.Progressions
