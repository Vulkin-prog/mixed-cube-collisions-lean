module

public import MixedCube.RowKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Three directions with the two U² norms kept separately -/

namespace Collisions.Zero
open Finset Real Filter Complements Plane Columns Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable [Field K] [Fintype K] {u v w l : K × K} {f g h₁ h₂ : K → ℂ}


theorem step_energy (hu : det u v ≠ 0) (f : K → ℂ) :
    (𝔼 t : K, ‖𝔼 x, multiplicativeDerivative f (dot u (t • perp v)) x‖^2) =
      (gowersNorm 2 f ^ 2)^2 := by
  rw [uniform hu (fun t => ‖𝔼 x, multiplicativeDerivative f t x‖^2),← pow_mul]
  simpa only [Nat.zero_add,gowersNorm_one,Nat.reducePow,Nat.reduceMul] using (gowersNorm_derivative 0 f).symm

theorem two_diff (hu : det u v ≠ 0) (f g : K → ℂ) (z : K × K) :
    (𝔼 x, multiplicativeDerivative (fun x => f (dot u x) * g (dot v x)) z x) =
      (𝔼 x, multiplicativeDerivative f (dot u z) x) *
      (𝔼 x, multiplicativeDerivative g (dot v z) x) := by
  rw [← two_rows hu]
  refine expect_congr rfl fun x _ => ?_
  simp only [multiplicativeDerivative,field_add,star_mul]
  ring

theorem three (huv : det u v ≠ 0) (huw : det u w ≠ 0) (hvw : det v w ≠ 0)
    (f g h : K → ℂ) :
    ‖𝔼 x, f (dot u x) * g (dot v x) * h (dot w x)‖ ≤
      gowersNorm 2 f * gowersNorm 2 g * l2 h := by
  have he := remove_row huw (fun x => f (dot u x) * g (dot v x)) h
  simp_rw [two_diff huv, norm_mul] at he
  have hc := expect_mul_sq_le_sq_mul_sq univ
    (fun t : K => ‖𝔼 x, multiplicativeDerivative f (dot u (t • perp w)) x‖)
    (fun t : K => ‖𝔼 x, multiplicativeDerivative g (dot v (t • perp w)) x‖)
  rw [step_energy huw,step_energy hvw,← mul_pow] at hc
  have hn := mul_nonneg (gowersNorm_nonneg 1 f) (gowersNorm_nonneg 1 g)
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (mul_nonneg hn (l2_nonneg h))
  rw [mul_pow, mul_pow]
  exact he.trans (mul_le_mul_of_nonneg_right
    (le_of_pow_le_pow_left₀ (by decide) (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hc) (sq_nonneg _))

omit [Field K] in
theorem holder (f g h : K → ℝ) :
    (𝔼 x, f x * g x * h x)^4 ≤ (𝔼 x, f x^4)*(𝔼 x, g x^4)*(𝔼 x, h x^2)^2 := by
  have ha := expect_mul_sq_le_sq_mul_sq univ (fun x => f x * g x) h
  have hb := expect_mul_sq_le_sq_mul_sq univ (fun x => f x^2) (fun x => g x^2)
  simp only [← mul_pow,← pow_mul, Nat.reduceMul] at hb
  rw [show 4 = 2*2 from rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) ha 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

end
end
end Collisions.Zero
