module

public import MixedCube.PinBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The nonzero integers in the successive divisor choices -/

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

namespace Fits

variable (h : Fits Y a d X Z π₁)
include h


theorem targets :
    Z.1 * dot π₁.first Z ≠ 0 ∧ Z.2 * dot (π₁.right.row π₁.left) Z.swap ≠ 0 := by
  obtain ⟨_,_,_,_,hl,_,h₁,h₂⟩ := h
  obtain ⟨he,hf⟩ := row_eval π₁ Z hl.snd
  rw [last_dot,hf,he]
  exact ⟨mul_ne_zero h₁.nz (mul_ne_zero hl.den h₁.support),
    mul_ne_zero h₂.nz (neg_ne_zero.mpr (mul_ne_zero hl.den h₂.support))⟩

theorem divides (hA : parallel π₂.first π₁.first) (hB : parallel π₂.last π₁.last) :
    π₁.left.p ∣ Z.1 * dot π₂.first Z ∧
    π₁.right.p ∣ Z.2 * dot (π₂.right.row π₂.left) Z.swap := by
  obtain ⟨_,_,_,_,hl,_,h₁,h₂⟩ := h
  obtain ⟨he,hf⟩ := row_eval π₁ Z hl.snd
  refine ⟨prime_test (v₁ := π₁.left) (v₂ := π₁.right) h₁.prime h₁.regular h₁.test
    (he.symm ▸ dvd_mul_of_dvd_right h₁.test _) hA,
    prime_test (Z := Z.swap) h₂.prime h₂.regular h₂.test ?_ (last_parallel hB)⟩
  rw [last_dot,hf]
  exact dvd_neg.mpr (dvd_mul_of_dvd_right h₂.test _)

theorem ratios (he : π₁.code = π₂.code) :
    π₁.left.r ∣ π₂.left.p * X.1 - Z.1 ∧ π₁.right.r ∣ π₂.right.p * X.2 - Z.2 := by
  obtain ⟨_,_,_,_,_,_,h₁,h₂⟩ := h
  rw [show π₂.left.p = π₁.left.p from congrArg Prod.fst he.symm,
    show π₂.right.p = π₁.right.p from congrArg Prod.snd he.symm]
  exact ⟨h₁.divides,h₂.divides⟩

theorem ell_div (he : π₁.ratios = π₂.ratios) : π₁.ell ∣ π₂.cross Z := by
  obtain ⟨_,_,_,_,hl,_⟩ := h
  have hh : π₁.cross Z = π₂.cross Z := by
    rw [Pattern.cross,Pattern.cross,show π₁.left.r = π₂.left.r from congrArg Prod.fst he,
      show π₁.right.r = π₂.right.r from congrArg Prod.snd he]
  exact hh ▸ hl.ell_div

theorem common_g (h₁ : Location a d X Z π₂ s t u n) (he : Locked π₁ π₂) :
    π₁.g ∣ X.1*n-a := by
  obtain ⟨_,_,_,_,hl,_,hA,_⟩ := h
  rw [← (he.share hl h₁ hA.nonzero).1]
  exact hl.main

end Fits

end
end
end Collisions.Column
