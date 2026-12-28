module

public import KloostermanComplements.FourLines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Independent rows sample the product measure -/

namespace Collisions.Zero
open Finset Real Filter Complements Plane Columns Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable [Field K] [Fintype K] {u v w l : K × K} {f g h₁ h₂ : K → ℂ}


def coordinates (hu : det u v ≠ 0) : (K × K) ≃ K × K :=
  Equiv.ofBijective (fun x => (dot u x, dot v x)) (by
    apply Finite.injective_iff_bijective.mp
    intro x y he
    have e (z : K × K) : dot z x = dot z y := by
      rw [split_twist hu z x, split_twist hu z y]
      rw [show dot u x = dot u y from congrArg Prod.fst he,
        show dot v x = dot v y from congrArg Prod.snd he]
    exact Prod.ext (by simpa [dot] using e (1,0)) (by simpa [dot] using e (0,1)))

theorem two_rows (hu : det u v ≠ 0) (f g : K → ℂ) :
    (𝔼 x, f (dot u x) * g (dot v x)) = (𝔼 t, f t) * (𝔼 t, g t) := by
  rw [Fintype.expect_mul_expect]
  refine Eq.trans (Fintype.expect_equiv (coordinates hu) _
    (fun z => f z.1 * g z.2) (fun _ => rfl)) ?_
  simpa using expect_product' univ univ (fun x y => f x * g y)

def l2 (f : K → ℂ) := √(𝔼 x, ‖f x‖^2)

omit [Field K] in
theorem l2_nonneg (f : K → ℂ) : 0 ≤ l2 f := sqrt_nonneg _

omit [Field K] in
theorem l2_sq (f : K → ℂ) : l2 f ^ 2 = 𝔼 x, ‖f x‖^2 :=
  Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)

theorem projected (hu : det u v ≠ 0) (g : K → ℂ) :
    (𝔼 x, ‖g (dot v x)‖^2) = l2 g ^ 2 := by
  rw [l2_sq]
  refine Eq.trans (Fintype.expect_equiv (coordinates hu) _
    (fun z => ‖g z.2‖^2) (fun _ => rfl)) ?_
  refine Eq.trans ?_ (Fintype.expect_const (ι := K) (𝔼 y, ‖g y‖^2))
  rw [← expect_product' (univ : Finset K) univ (fun _ y => ‖g y‖^2), univ_product_univ]

omit [Fintype K] in
theorem step_dot (u v : K × K) (t : K) :
    dot u (t • perp v) = -(det u v) * t := by simp [dot,perp,det];ring

omit [Fintype K] in
theorem step_zero (v : K × K) (t : K) :
    dot v (t • perp v) = 0 := by rw [step_dot]; unfold det; ring

theorem uniform {A : Type*} [AddCommMonoid A] [Module ℚ≥0 A]
    (hu : det u v ≠ 0) (F : K → A) :
    (𝔼 t : K, F (dot u (t • perp v))) = 𝔼 x, F x := by
  simp_rw [step_dot]
  exact Fintype.expect_equiv (Equiv.mulLeft₀ _ (neg_ne_zero.mpr hu)) _ F (fun _ => rfl)

theorem l2_diff (f : K → ℂ) :
    (𝔼 h, l2 (multiplicativeDerivative f h)^2) = (l2 f ^ 2)^2 := by
  simp_rw [l2_sq, multiplicativeDerivative, norm_mul, norm_star, mul_pow]
  rw [expect_comm, sq (𝔼 x, ‖f x‖^2), Fintype.expect_mul_expect]
  refine expect_congr rfl fun x _ => ?_
  exact Fintype.expect_equiv (Equiv.addLeft x) _ _ fun h => rfl

end
end
end Collisions.Zero
