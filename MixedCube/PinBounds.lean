module

public import MixedCube.FixedCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Polynomial heights for the four successive divisor tests -/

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

theorem diff_size (hy : 2 ≤ Y) (hp : |(p:ℝ)| ≤ Y^2) (hm : |(m:ℝ)| ≤ Y^2)
    (hb : |(b:ℝ)| ≤ Y^2) : |((p*m-b:ℤ):ℝ)| ≤ Y^20 :=
  (narrow_diff hy (short_bound hp hm) (hb.trans (pow_le_pow_right₀ (by linarith)
    (by decide : 2 ≤ 4)))).trans (pow_le_pow_right₀ (by linarith) (by decide : 5 ≤ 20))

theorem dot_size (hy : 2 ≤ Y) (ha : |(A.1:ℝ)| ≤ Y^5) (hc : |(A.2:ℝ)| ≤ Y^5)
    (hb : |(Z.1:ℝ)| ≤ Y^2) (hd : |(Z.2:ℝ)| ≤ Y^2) :
    |((Z.1*dot A Z:ℤ):ℝ)| ≤ Y^20 := by
  have ht : 1 ≤ Y := by linarith
  have hp := zero_lt_one.trans_le ht
  simp only [dot,Int.cast_add,Int.cast_mul]
  rw [abs_mul]
  refine (mul_le_mul hb (abs_add_le ..) (abs_nonneg _) (sq_nonneg _)).trans ?_
  rw [abs_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul ha hb (abs_nonneg _) (by positivity))
    (mul_le_mul hc hd (abs_nonneg _) (by positivity))) (sq_nonneg _)).trans ?_
  exact le_trans (le_of_eq (by ring : _ = 2*Y^9)) ((mul_le_mul_of_nonneg_right hy
    (by positivity : 0 ≤ Y^9)).trans ((by ring : Y*Y^9 = Y^10).le.trans
    (pow_le_pow_right₀ ht (by decide))))

theorem row_height (hy : 2 ≤ Y) (h₁ : v₁.Admissible Y m b t)
    (h₂ : v₂.Admissible Y n c t) : |((v₁.row v₂).1:ℝ)| ≤ Y^5 ∧
      |((v₁.row v₂).2:ℝ)| ≤ Y^5 := by
  refine ⟨narrow_diff hy (short_bound h₁.kSize h₂.rSize) (short_bound h₁.rSize h₂.jSize),?_⟩
  simp only [Arm.row,mul_sub]
  exact narrow_diff hy (short_bound h₁.rSize h₁.jSize) (short_bound h₁.rSize h₁.kSize)

namespace Small

variable (h : Small Y a X Z)
include h


theorem first_size (f : Fits Y a d X Z π₁) :
    |((Z.1*dot π₁.first Z:ℤ):ℝ)| ≤ Y^20 := by
  obtain ⟨_,_,_,_,_,_,hl,hr⟩ := f
  obtain ⟨ha,hb⟩ := row_height h.large hl hr
  exact dot_size h.large ha hb h.Z₁ h.Z₂

theorem last_size (f : Fits Y a d X Z π₁) :
    |((Z.2*dot (π₁.right.row π₁.left) Z.swap:ℤ):ℝ)| ≤ Y^20 := by
  obtain ⟨_,_,_,_,_,_,hl,hr⟩ := f
  obtain ⟨ha,hb⟩ := row_height h.large hr hl
  exact dot_size (Z := Z.swap) h.large ha hb h.Z₂ h.Z₁

theorem cross_size (f : Fits Y a d X Z π₁) : |(π₁.cross Z:ℝ)| ≤ Y^20 := by
  obtain ⟨_,_,_,_,_,_,hl,hr⟩ := f
  exact (narrow_diff h.large (short_bound hr.rSize h.Z₁) (short_bound hl.rSize h.Z₂)).trans
    (pow_le_pow_right₀ (by linarith [h.large]) (by decide : 5 ≤ 20))

end Small

end
end
end Collisions.Column
