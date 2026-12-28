module

public import MixedCube.PinPrime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Necessary arithmetic tests on a pair of rows at fixed columns -/

namespace Collisions.Column
open Finset Real Filter Complements Plane Rows Amplification
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology

variable {ι κ μ : Type*} {S : Finset ι} {f : ι → κ} {g : ι → μ}
  {a b c d p q r s t u v w i j k l m n x y z : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ : ℝ} {e o : ℕ}

variable {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
    {s₁ s₂ t₁ t₂ u₁ u₂ n₁ n₂ : ℤ}

structure Location (a d : ℤ) (X Z : Point) (π₁ : Pattern) (s t u n : ℤ) : Prop where
  minor : π₁.minor = π₁.ell*d
  den : π₁.minor ≠ 0
  fst : π₁.cross X = d*s
  snd : π₁.cross Z = π₁.minor*t
  cop : IsCoprime s t
  lower : 1 ≤ u
  upper : u ≤ t
  bezout : t ∣ s*u-a
  line : π₁.left.r*n = s*π₁.left.p-t*π₁.ell
  left : Z.1 = π₁.left.j*t+π₁.left.r*u
  right : Z.2 = π₁.right.j*t+π₁.right.r*u
  main : π₁.g ∣ X.1*n-a
  exc : X.1*n ≠ a

structure Arm.Admissible (Y : ℝ) (m b t : ℤ) (v : Arm) : Prop where
  prime : Prime v.p
  regular : ¬ v.p ∣ v.r
  primeSize : |(v.p:ℝ)| ≤ Y^2
  rSize : |(v.r:ℝ)| ≤ Y^2
  jSize : |(v.j:ℝ)| ≤ Y^2
  kSize : |(v.k:ℝ)| ≤ Y^2
  nz : b ≠ 0
  divides : v.r ∣ v.p*m-b
  exclude : v.p*m ≠ b
  test : v.p ∣ b+(v.k-v.j)*t
  support : b+(v.k-v.j)*t ≠ 0

structure Small (Y : ℝ) (a : ℤ) (X Z : Point) : Prop where
  large : 2 ≤ Y
  target : |(a:ℝ)| ≤ Y^2
  X₁ : |(X.1:ℝ)| ≤ Y^2
  X₂ : |(X.2:ℝ)| ≤ Y^2
  Z₁ : |(Z.1:ℝ)| ≤ Y^2
  Z₂ : |(Z.2:ℝ)| ≤ Y^2

def Fits (Y : ℝ) (a d : ℤ) (X Z : Point) (π₁ : Pattern) :=
  ∃ s t u n, Location a d X Z π₁ s t u n ∧ |(n:ℝ)| ≤ Y^2 ∧
    π₁.left.Admissible Y X.1 Z.1 t ∧ π₁.right.Admissible Y X.2 Z.2 t

theorem Arm.Admissible.nonzero (h : v₁.Admissible Y m b t) : v₁.r ≠ 0 :=
  fun he => h.regular (by rw [he];exact dvd_zero _)

namespace Location

variable (h : Location a d X Z π₁ s t u n)
include h


theorem d_ne : d ≠ 0 := right_ne_zero_of_mul (h.minor ▸ h.den)
theorem t_pos : 0 < t := h.lower.trans h.upper

theorem ell_div : π₁.ell ∣ π₁.cross Z := by
  rw [h.snd,h.minor]
  exact dvd_mul_of_dvd_left (dvd_mul_right ..) _

theorem cross_ne : π₁.cross Z ≠ 0 := by
  rw [h.snd]
  exact mul_ne_zero h.den h.t_pos.ne'

theorem u_unique (hl : 1 ≤ v) (hu : v ≤ t) (hd : t ∣ s*v-a) : u = v := by
  have he : t ∣ s*(u-v) := by
    rw [mul_sub,← sub_sub_sub_cancel_right _ _ a]
    exact dvd_sub h.bezout hd
  apply sub_eq_zero.mp
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h.cop.symm.dvd_of_dvd_mul_left he)
    (by have := h.lower;have := h.upper;omega)

end Location

end
end
end Collisions.Column
