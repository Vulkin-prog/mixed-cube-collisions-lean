module

public import MixedCube.ThreeWays
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The four-factor estimate at frequency zero -/

namespace Collisions.Zero
open Finset Real Filter Complements Plane Columns Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable [Field K] [Fintype K] {u v w l : K × K} {f g h₁ h₂ : K → ℂ}


def slice (u v : K × K) (f : K → ℂ) (t : K) :=
  multiplicativeDerivative f (dot u (t • perp v))

theorem u_slice (hu : det u v ≠ 0) (f : K → ℂ) :
    (𝔼 t, gowersNorm 2 (slice u v f t) ^ 4) = (gowersNorm 3 f ^ 2)^4 := by
  unfold slice
  rw [uniform hu (fun t => gowersNorm 2 (multiplicativeDerivative f t) ^ 4),← pow_mul]
  exact (gowersNorm_derivative 1 f).symm

theorem h_slice (hu : det u v ≠ 0) (f : K → ℂ) :
    (𝔼 t, l2 (slice u v f t)^2) = (l2 f ^ 2)^2 := by
  unfold slice
  rw [uniform hu (fun t => l2 (multiplicativeDerivative f t)^2),l2_diff]

theorem three_diff (huv : det u v ≠ 0) (huw : det u w ≠ 0) (hvw : det v w ≠ 0)
    (l : K × K) (f g h : K → ℂ) (t : K) :
    ‖𝔼 x, multiplicativeDerivative (fun x => f (dot u x) * g (dot v x) * h (dot w x))
      (t • perp l) x‖ ≤
      gowersNorm 2 (slice u l f t) * gowersNorm 2 (slice v l g t) * l2 (slice w l h t) := by
  refine le_trans (le_of_eq ?_) (three huv huw hvw _ _ _)
  congr 1
  refine expect_congr rfl fun x _ => ?_
  simp only [slice,multiplicativeDerivative,field_add,star_mul]; ring

/-- Equation (four). Two eliminations by translations in kernels suffice. -/
theorem four (huv : det u v ≠ 0) (huw : det u w ≠ 0) (hvw : det v w ≠ 0)
    (hul : det u l ≠ 0) (hvl : det v l ≠ 0) (hwl : det w l ≠ 0)
    (f g h k : K → ℂ) :
    ‖𝔼 x, f (dot u x) * g (dot v x) * h (dot w x) * k (dot l x)‖ ≤
      gowersNorm 3 f * gowersNorm 3 g * l2 h * l2 k := by
  have he := remove_row hul (fun x => f (dot u x) * g (dot v x) * h (dot w x)) k
  have hh := holder (fun t => gowersNorm 2 (slice u l f t)) (fun t => gowersNorm 2 (slice v l g t))
    (fun t => l2 (slice w l h t))
  rw [u_slice hul,u_slice hvl,h_slice hwl,← pow_mul (l2 h ^ 2),show 2*2 = (4:ℕ) from rfl,← mul_pow,← mul_pow] at hh
  have ht := le_of_pow_le_pow_left₀ (by decide)
    (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) hh
  have hn := mul_nonneg (gowersNorm_nonneg 2 f) (gowersNorm_nonneg 2 g)
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0)
    (mul_nonneg (mul_nonneg hn (l2_nonneg h)) (l2_nonneg k))
  simp only [mul_pow]
  exact he.trans (mul_le_mul_of_nonneg_right
    ((expect_le_expect (fun t _ => three_diff huv huw hvw l f g h t)).trans ht) (sq_nonneg _))

end
end
end Collisions.Zero
