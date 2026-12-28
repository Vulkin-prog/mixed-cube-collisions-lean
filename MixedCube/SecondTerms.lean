module

public import MixedCube.MixedModuli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Coordinates of the second square, retaining its original exclusion -/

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

@[ext] structure Base where
  s : ℕ
  d : ℤ
  ell : ℤ
  left : Arm
  right : Arm
deriving DecidableEq

@[ext] structure Summand where
  data : Base
  z : Point
  g : ℤ
deriving DecidableEq

def Base.pattern (b : Base) (g : ℤ := 0) : Pattern := ⟨g,b.ell,b.left,b.right⟩
def Base.main (b : Base) := (b.s,b.ell,b.left.p,b.right.p)
def Base.ratios (b : Base) := (b.left.r,b.right.r)
def Base.common (b : Base) := b.left.r.gcd b.right.r
def Base.step (b : Base) := b.left.r.lcm b.right.r
def Base.three (b : Base) := b.ell*b.left.p*b.right.p
def Base.modulus (b : Base) := b.step*b.three.natAbs

def Base.difference (a : ℤ) (b : Base) (z : Point) :=
  (b.left.j*b.s+b.left.r*z.2)*(b.s*b.left.p-z.1*b.ell) - a*b.left.r*b.ell

structure Side (a : ℤ) (s : ℕ) (l : ℤ) (A : Arm) (z : Point) : Prop where
  r : A.r ∣ s*A.p-z.1*l
  p : A.p ∣ s*A.k*z.1+A.r*(a+z.1*z.2)
  cop : IsCoprime A.r l
  reg : IsCoprime A.p (A.r*z.1)

structure Hit (a : ℤ) (K J : ℝ) (b : Base) (z : Point) : Prop where
  inverse : (b.s:ℤ) ∣ a+z.1*z.2
  t : |(z.1:ℝ)| ≤ K*b.s
  v : |((b.left.j*b.s+b.left.r*z.2:ℤ):ℝ)| ≤ K*J*b.s
  ell : b.ell ∣ b.left.j*b.s+b.left.r*z.2
  left : Side a b.s b.ell b.left z
  right : Side a b.s b.ell b.right z

structure Range (Y K G L R J B₀ : ℝ) (a : ℤ) (b : Base) : Prop where
  sLarge : L^81 ≤ (b.s:ℝ)
  sSmall : (b.s:ℝ) ≤ K*B₀
  aUnit : IsCoprime (b.s:ℤ) a
  boxed : Boxed K G L R J b.d (b.pattern 0)
  large : R ≤ |(b.right.r:ℝ)|
  diff : b.left.p ≠ b.right.p
  gap : |((b.left.p-b.right.p:ℤ):ℝ)| ≤ Y^20
  hdiv : (b.common:ℤ) ∣ b.left.p-b.right.p
  minor : b.d ≠ 0
  small : |(b.d:ℝ)| ≤ K*R*J/L
  cop : IsCoprime b.ell b.left.p
  rel : IsCoprime (b.ell*b.left.p) b.right.p
  regular : b.modulus.Coprime b.s
  top : (b.modulus:ℝ) ≤ L^12
  bottom : L^3 ≤ (b.three.natAbs:ℝ)

structure Member (Y K G L R J B₀ : ℝ) (a : ℤ) (w : Summand) : Prop where
  range : Range Y K G L R J B₀ a w.data
  hit : Hit a K J w.data w.z
  exclude : w.data.difference a w.z ≠ 0
  height : |(w.data.difference a w.z:ℝ)| ≤ Y^20
  gdiv : w.g ∣ w.data.difference a w.z

end
end
end Collisions.Second
