module

public import MixedCube.MeanReading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Linear summation on the active classes with a projection on the others -/

namespace Collisions.Determinant
open Finset Real Filter Complements Plane Columns Sampling.Cubes Peaks
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable {q g e c r₀ : ℕ} {u t s D₀ : ℤ} {T A C K₀ E ρ Z I P : ℝ} {β α w v : Point}

variable {G : Finset Gate} {b₁ : Gate} {Ω : Finset Point} {ω : Point → Point} {Q : Quad p}

variable {C₀ F : Tube} {b₂ : Gate} {δ₁ : ℤ}

variable {f : ℝ} {a₁ a₂ : ℝ} {i : Fin F.levels}

variable [NeZero m] {R₀ : Finset (Residue m)} {I₀ : Finset ℤ}
  {j₀ : ZMod m} {τ : Residue m} {v₀ : (ZMod m)ˣ}

variable {W₀ : Point → Point → ℂ} {χ : Point → ℂ}


def localForm (E : Finset (Residue m)) (F : Tube) (x : Point) :
    (Point → Point → ℂ) →ₗ[ℂ] ℂ where
  toFun := localRead E F x
  map_add' W V := by
    unfold localRead
    split
    · unfold fibre
      rw [← expect_add_distrib]
      refine expect_congr rfl fun v _ => ?_
      unfold rowSum
      rw [← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      simp only [readAt,Pi.add_apply]
      split <;> ring
    simp [meanRead,expect_add_distrib,add_mul]
  map_smul' z W := by
    simp only [RingHom.id_apply,smul_eq_mul]
    unfold localRead
    split
    · unfold fibre
      rw [mul_expect]
      refine expect_congr rfl fun v _ => ?_
      unfold rowSum
      rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      simp only [readAt,Pi.smul_apply,smul_eq_mul]
      split <;> ring
    simp [meanRead,← mul_expect,mul_assoc]

def testForm (E : Finset (Residue m)) (F : Tube) (Q : Quad p) :
    (Point → Point → ℂ) →ₗ[ℂ] ℂ where
  toFun W := ∑ x ∈ visible (square F.outer), localForm E F x W * Q.weight x
  map_add' W V := by simp [add_mul,sum_add_distrib]
  map_smul' z W := by simp [mul_sum,mul_assoc]

theorem testForm_eq (E : Finset (Residue m)) (F : Tube) (Q : Quad p) (W : Point → Point → ℂ) :
    testForm E F Q W =
      ∑ x ∈ visible (square F.outer), localRead E F x W * Q.weight x := rfl

theorem Supported.sum (h : Supported R₀ F W₀) (Q : Quad p) :
    testForm R₀ F Q W₀ =
      ∑ x ∈ visible (square F.outer), fibre F x m W₀ * Q.weight x :=
  sum_congr rfl (fun _ hx => congrArg (· * _) (h.live (mem_visible.mp hx).2))

def tailCost (F : Tube) (L : ℝ) := 9*F.outer^2*(1/L^1100)

theorem accumulated (hF : Smooth F L) (hm : (m:ℝ) ≤ L^98) (E : Finset (Residue m))
    (Q : Quad p) (α β : Point) :
    ‖testForm E F Q (tone m α β) -
      ∑ x ∈ visible (square F.outer), longRead E F L x α β * Q.weight x‖ ≤ tailCost F L := by
  rw [testForm_eq,← sum_sub_distrib]
  have hc : ((visible (square F.outer)).card : ℝ) ≤ 9 * F.outer^2 :=
    le_trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
      (square_size (((one_le_pow₀ hF.one).trans hF.radius).trans F.nested))
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity)))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x _ => ?_
  rw [← sub_mul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Q.bound _)).trans (tone_approx hF hm E x α β)

end
end
end Collisions.Determinant
