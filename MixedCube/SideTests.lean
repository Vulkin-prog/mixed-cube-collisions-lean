module

public import MixedCube.SecondTerms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Recovering the two residue restrictions directly from the equations -/

namespace Collisions.Second
open Finset Real Filter Complements Plane Rows Amplification Column
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology

variable {ι κ μ : Type*} {S : Finset ι} {f : ι → κ} {g : ι → μ}
  {a b c d p q r s t u v w i j k l m n x y z : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ : ℝ} {e o : ℕ}

variable {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
    {s₁ s₂ t₁ t₂ u₁ u₂ n₁ n₂ : ℤ}

variable {M₀ D₀ E₀ s₀ h : ℕ} {P : Finset Point} {B₀ : ℝ} {a₁ a₂ : ℤ}

variable {b₁ b₂ b₃ : Base} {F F₁ F₂ F₃ F₄ : Finset Base} {w₁ w₂ : Summand}
    {U₁ U₂ : Finset Summand}

theorem Side.same_t (h₁ : Side a s₀ l v₁ A) (h₂ : Side a s₀ l v₁ B) :
    v₁.r ∣ A.1-B.1 := by
  refine h₁.cop.dvd_of_dvd_mul_left ?_
  convert dvd_sub h₂.r h₁.r using 1
  ring

theorem Side.same_v (h₁ : Side a s₀ l v₁ A) (h₂ : Side a s₀ l v₁ B)
    (ht : v₁.p ∣ A.1-B.1) : v₁.p ∣ A.2-B.2 := by
  refine h₁.reg.dvd_of_dvd_mul_left ?_
  convert dvd_sub (dvd_sub h₁.p h₂.p)
    (dvd_mul_of_dvd_left ht ((s₀:ℤ)*v₁.k+v₁.r*B.2)) using 1
  ring

theorem Hit.same_v (h₁ : Hit a K J b₁ A) (h₂ : Hit a K J b₁ B)
    (hr : Range Y K G L R J B₀ a b₁)
    (ht : (b₁.three.natAbs:ℤ) ∣ A.1-B.1) : (b₁.three.natAbs:ℤ) ∣ A.2-B.2 := by
  rw [Int.natAbs_dvd,Base.three] at ht ⊢
  refine hr.rel.mul_dvd (hr.cop.mul_dvd ?_ (h₁.left.same_v h₂.left
    ((dvd_mul_of_dvd_left (dvd_mul_left ..) _).trans ht))) (h₁.right.same_v h₂.right
    ((dvd_mul_left ..).trans ht))
  refine h₁.left.cop.symm.dvd_of_dvd_mul_left ?_
  rw [mul_sub]
  exact (by simpa only [add_sub_add_left_eq_sub] using dvd_sub h₁.ell h₂.ell)

theorem Hit.same_t (h₁ : Hit a K J b₁ A) (h₂ : Hit a K J b₁ B) :
    (b₁.step:ℤ) ∣ A.1-B.1 :=
  Int.coe_lcm_dvd (h₁.left.same_t h₂.left) (h₁.right.same_t h₂.right)

theorem Hit.width (h₁ : Hit a K J b₁ A) (h₂ : Hit a K J b₁ B)
    (hr : Range Y K G L R J B₀ a b₁) (hp : 0 < R) :
    (A.2:ℝ)-B.2 ≤ 2*K*J/R*b₁.s := by
  have hh : R ≤ |(b₁.left.r:ℝ)| := hr.boxed.dyad.1
  refine (le_abs_self _).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  refine (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans ?_
  have h := (abs_sub _ _).trans (add_le_add h₁.v h₂.v)
  push_cast at h
  rw [← abs_mul,show ((A.2:ℝ)-B.2)*b₁.left.r =
    (b₁.left.j*b₁.s + b₁.left.r*(A.2:ℝ))-(b₁.left.j*b₁.s + b₁.left.r*(B.2:ℝ)) by ring]
  exact h.trans_eq (by ring)

end
end
end Collisions.Second
