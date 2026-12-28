module

public import MixedCube.TwoRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Cauchy–Schwarz in the kernel of one row -/

namespace Collisions.Zero
open Finset Real Filter Complements Plane Columns Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable [Field K] [Fintype K] {u v w l : K × K} {f g h₁ h₂ : K → ℂ}


theorem average_kernel (v : K × K) (G : K × K → ℂ) (g : K → ℂ) :
    (𝔼 x, G x * g (dot v x)) = 𝔼 x, (𝔼 t : K, G (x + t • perp v)) * g (dot v x) := by
  simp_rw [expect_mul]
  rw [expect_comm (s := (univ : Finset (K × K)))]
  refine Eq.trans (Fintype.expect_const (ι := K) _).symm ?_
  refine expect_congr rfl fun t _ => ?_
  symm
  refine Fintype.expect_equiv (Equiv.addRight (t • perp v)) _ _ ?_
  intro x
  rw [Equiv.coe_addRight,field_add,step_zero,add_zero]

theorem square_kernel (v : K × K) (G : K × K → ℂ) :
    (𝔼 x, ‖𝔼 t : K, G (x + t • perp v)‖ ^ 2) =
      (𝔼 t : K, 𝔼 x, multiplicativeDerivative G (t • perp v) x).re := by
  rw [Rectangles.mean_square_family_eq_cross_re (fun t x => G (x + t • perp v))]
  congr 1
  refine Eq.trans ?_ (Fintype.expect_const (ι := K) _)
  refine expect_congr rfl fun t _ => ?_
  symm
  refine Fintype.expect_equiv (Equiv.addLeft t) _ _ fun k => ?_
  symm
  refine Fintype.expect_equiv (Equiv.addRight (t • perp v)) _ _ fun x => ?_
  simp only [multiplicativeDerivative,Equiv.coe_addLeft,Equiv.coe_addRight,add_smul,add_assoc]

theorem remove_row (hu : det u v ≠ 0) (G : K × K → ℂ) (g : K → ℂ) :
    ‖𝔼 x, G x * g (dot v x)‖ ^ 2 ≤
      (𝔼 t : K, ‖𝔼 x, multiplicativeDerivative G (t • perp v) x‖) * l2 g^2 := by
  rw [average_kernel]
  have hc := norm_expect_mul_star_sq_le (fun x => 𝔼 t : K, G (x + t • perp v))
    (fun x => star (g (dot v x)))
  simp only [star_star,norm_star] at hc
  rw [square_kernel,projected hu] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right ((Complex.re_le_norm _).trans
    (RCLike.norm_expect_le (K := ℂ))) (sq_nonneg _))

end
end
end Collisions.Zero
