module

public import MixedCube.TestAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Exact dilation into a single factor of a product -/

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


def displaced (b : ℕ) (u : ℕ → ℂ) (i : ℕ) := if b ∣ i then u (i/b) else 0

def dilate (b : ℕ) (P : Test) : Test where
  toFun g := P (fun m => g (b*m))
  map_add' f g := map_add P (fun m => f (b*m)) (fun m => g (b*m))
  map_smul' z f := map_smul P z (fun m => f (b*m))

theorem dilate_apply (b : ℕ) (P : Test) (g : ℕ → ℂ) :
    dilate b P g = P (fun m => g (b*m)) := rfl

theorem displaced_apply (hb : 0 < b₀) (hU : 0 ≤ U) (u : ℕ → ℂ) :
    dilate b₀ (onSet (box U) u) = onSet (box (b₀*U)) (displaced b₀ u) := by
  ext g
  simp only [dilate_apply,onSet_apply,displaced,ite_mul,zero_mul,← sum_filter]
  have he : (b₀:ℝ)*U/b₀ = U := by field_simp
  have hh : (∑ i ∈ box (b₀*U) with b₀ ∣ i, u (i/b₀)*g i) =
      ∑ m ∈ box (b₀*U/b₀), u (b₀*m/b₀)*g (b₀*m) :=
    Model.slab_multiples (by positivity) hb (fun i => u (i/b₀)*g i)
  simpa only [he,Nat.mul_div_cancel_left _ hb] using hh.symm

theorem displaced_point (hb : 0 < b₀) (hU : 0 ≤ U) (ha : 0 ≤ A) (hu : Point U A u) :
    Point (b₀*U) A (displaced b₀ u) := by
  intro i hi
  rw [displaced]
  split
  next hd =>
    apply hu
    have hh := (Model.scale_slab (i:=i/b₀) (U:=b₀*U) (by positivity) hb).mp
      (by rw [Nat.mul_div_cancel' hd];exact hi)
    rwa [show (b₀:ℝ)*U/b₀ = U by field_simp] at hh
  simpa using ha

theorem dilate_left (b : ℕ) (P R : Test) :
    dilate b (combine P R) = combine (dilate b P) R := by
  ext g
  simp only [combine_apply,dilate_apply,mul_assoc]

theorem dilate_right (b : ℕ) (P R : Test) :
    dilate b (combine P R) = combine P (dilate b R) := by
  ext g
  simp only [combine_apply,dilate_apply,mul_left_comm b]

theorem common_dilate (P : Test) (a : ℤ) (b : ℕ) (W Q : ℝ) :
    ∑ q ∈ box Q, common P a b W q ≤
      ∑ q ∈ moduli a Q, ‖error (dilate b P) W q (target a q)‖ := by
  rw [moduli,sum_filter]
  refine sum_le_sum fun q _ => ?_
  unfold common
  by_cases ha : IsCoprime (q:ℤ) a
  · rw [ite_eq_left ha]
    split
    · exact le_rfl
    exact norm_nonneg _
  simp [ha]

end
end
end Collisions.Progressions
