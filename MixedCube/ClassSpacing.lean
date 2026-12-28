module

public import MixedCube.ClassRaw
public import MixedCube.SmallClasses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Bounds on arbitrary weighted subintervals with no conductor loss -/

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

def span (I : Finset ℕ) (H : ℝ) :=
  ∀ i ∈ I, ∀ j ∈ I, (i:ℝ)-j ≤ H

theorem count_class (hq : 0 < q) (hH : 0 ≤ H) (hi : span I H) (c : ℕ) :
    ((I.filter (fun n : ℕ => (n:ZMod q) = c)).card:ℝ) ≤ 1 + H/q := by
  refine packing (fun n : ℕ => (n:ℝ)) (by positivity) hH ?_ ?_
  · exact fun i hi' j hj => hi i (mem_filter.mp hi').1 j (mem_filter.mp hj).1
  intro i hi' j hj hn
  have he : (q:ℤ) ∣ (i:ℤ)-j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
      (mem_filter.mp hi').2,(mem_filter.mp hj).2,sub_self]
  simpa only [Int.cast_natCast,Int.cast_sub,Nat.abs_cast] using
    Bilinear.step_bound he (sub_ne_zero.mpr (by exact_mod_cast hn))

theorem raw_price (hq : 0 < q) (hH : 0 ≤ H) (hi : span I H)
    (ha : 0 ≤ A) (hu : ∀ i ∈ I, ‖u i‖ ≤ A) (c : ℕ) :
    ‖onSet I u (rawTest q c)‖ ≤ (1+H/q)*A := by
  have he : onSet I u (rawTest q c) = ∑ n ∈ I.filter (fun n : ℕ => (n:ZMod q) = c), u n := by
    simp only [onSet_apply,rawTest,mul_ite,mul_one,mul_zero,sum_filter]
  rw [he]
  refine (norm_sum_le ..).trans ?_
  refine (sum_le_sum (g:=fun _ => A) (fun n hn => hu n (mem_filter.mp hn).1)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (count_class hq hH hi c) ha

theorem local_price (hq : 0 < q) (hc : c.Coprime q) (hH : 0 ≤ H) (hi : span I H)
    (ha : 0 ≤ A) (hu : ∀ i ∈ I, ‖u i‖ ≤ A) (W : ℝ) :
    ‖error (onSet I u) W q c‖ ≤ (1+tau q^2)*((1+H/q)*A) := by
  have : NeZero q := ⟨hq.ne'⟩
  exact error_price hc (fun i _ => raw_price hq hH hi ha hu i) W

end
end
end Collisions.Progressions
