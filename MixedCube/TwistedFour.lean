module

public import MixedCube.FourWays
public import KloostermanComplements.SquareHarmonics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Completing a product of four forms with an additive twist -/

namespace Collisions.Zero
open Finset Real Filter Complements Plane Columns Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable [Field K] [Fintype K] {u v w l : K × K} {f g h₁ h₂ : K → ℂ}


omit [Field K] in
theorem l2_le {f g : K → ℂ} (h : ∀ x, ‖f x‖ ≤ ‖g x‖) : l2 f ≤ l2 g :=
  Real.sqrt_le_sqrt (expect_le_expect (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (h x) 2))

omit [Field K] in
theorem l2_eq {f g : K → ℂ} (h : ∀ x, ‖f x‖ = ‖g x‖) : l2 f = l2 g :=
  (l2_le (fun x => (h x).le)).antisymm (l2_le (fun x => (h x).ge))

def mass (f g h k : K → ℂ) := gowersNorm 3 f * gowersNorm 3 g * l2 h * l2 k

theorem mass_nn (f g h k : K → ℂ) : 0 ≤ mass f g h k :=
  mul_nonneg (mul_nonneg (mul_nonneg (gowersNorm_nonneg 2 f) (gowersNorm_nonneg 2 g))
    (l2_nonneg _)) (l2_nonneg _)

structure Independent (u v w l : K × K) : Prop where
  uv : det u v ≠ 0
  uw : det u w ≠ 0
  vw : det v w ≠ 0
  ul : det u l ≠ 0
  vl : det v l ≠ 0
  wl : det w l ≠ 0

def atRows (u v w l : K × K) (f g h k : K → ℂ) (x : K × K) :=
  f (dot u x)*g (dot v x)*h (dot w x)*k (dot l x)

theorem character_sum (hi : Independent u v w l) (f g h k : K → ℂ)
    (ψ : AddChar K ℂ) (z : K × K) :
    ‖∑ x, ψ (dot z x)*atRows u v w l f g h k x‖ ≤ (Fintype.card K:ℝ)^2 * mass f g h k := by
  let c (a : K) (F : K → ℂ) (x : K) := ψ (a*x)*F x
  have he (a : K) (F : K → ℂ) : l2 (c a F) = l2 F := l2_eq (by simp [c,AddChar.norm_apply])
  have ht := four hi.uv hi.uw hi.vw hi.ul hi.vl hi.wl f g (c (det z l/det w l) h)
    (c (det w z/det w l) k)
  rw [he,he] at ht
  rw [← card_mul_expect,norm_mul,Complex.norm_natCast,card_univ,Fintype.card_prod,Nat.cast_mul,← sq]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) ht) (sq_nonneg _)
  congr 1
  refine expect_congr rfl fun x _ => ?_
  rw [split_twist hi.wl z x,AddChar.map_add_eq_mul]
  unfold c atRows
  ring

end
end
end Collisions.Zero
