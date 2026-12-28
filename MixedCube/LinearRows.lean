module

public import MixedCube.LinearArithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Row vectors on primitive frames for the periodic linear tests -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column Determinant
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ μ : Type*} {s₀ t₀ : Finset ι} {f : ι → κ} {g₀ : ι → μ}
  {a b c d p q r s t u v g k l m n z e j h : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ S ρ : ℝ} {p₀ m₀ i₀ j₀ : ℕ}

variable {w : Stage} {e₁ e₂ e₃ : Link} {z₁ z₂ : Atom} {F ξ γ : ℤ → ℂ}
  {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
  {m₁ m₂ n₁ n₂ q₁ q₂ p₁ p₂ r₁ r₂ j₁ j₂ k₁ k₂ b₁ b₂ : ℤ}

variable {I₁ I₂ I₃ : Finset Link} {F₁ F₂ : Finset Atom} {w₁ w₂ : Stage}
  {l₁ l₂ u₁ u₂ s₁ s₂ t₁ t₂ : ℤ}

variable {o o₁ o₂ o₃ : Row} {O O₁ O₂ : Finset Row} {r₀ : ℤ}

variable {D₂ D₃ D₄ : Finset (Row × Row)} {z₃ z₄ z₅ : Row × Row}
  {F₀ : ZMod p₀ → ℂ}

variable {i₁ i₂ : Code} {z₆ z₇ z₈ : Four} {D₅ D₆ D₇ : Finset Four} {e₀ c₀ : ℕ}

variable {v₄ v₅ v₆ : Values} {b₃ b₄ : Bool} {η₁ η₂ η₃ : Bool × Bool}
    {π₄ π₅ : Pattern × Pattern} {I₄ I₅ : Finset (Pattern × Pattern)} {z₉ z₁₀ : Point × Point}

variable {θ θ₁ θ₂ : Packet} {σ₀ σ₁ : (Bool × Bool) × (Bool × Bool)} {x y : Point}
    {B₁ B₂ : Finset (Point × Point)}

variable {φ φ₁ φ₂ : (ℕ × ℕ) × (ℕ × ℕ)} {f₁ f₂ : ℕ × ℕ}
    {d₁ d₂ d₃ d₄ : ℕ}

variable {M₀ : ℕ} {S₀ T₀ : Point → Point → Prop} {W₀ : Point → Point → ℂ}
  {α β : Point} {a₁ a₂ a₃ a₄ : ℤ}


def cofactor (p : Pattern) : Point := (-p.right.j,p.left.j)
def normalZ (p : Pattern) (h : Arm) (j : ℤ) := -h.r • cofactor p - j • p.coeff
def normalX (p : Pattern) (h : Arm) (j : ℤ) := (h.r*h.p) • cofactor p + (j*h.p) • p.coeff

theorem coeff_cross (p : Pattern) (X : Point) : dot p.coeff X = p.cross X := by
  simp only [dot,Pattern.coeff,Pattern.cross];ring

theorem cofactor_det (p : Pattern) (X : Point) : dot (cofactor p) X = det p.offsets X := by
  simp only [dot,cofactor,Pattern.offsets,det];ring

theorem diffAt_linear (c : ℤ) (p : Pattern) (h : Arm) (x X : Point) :
    diffAt p h (c • x) X = dot ((-c) • p.coeff) x + dot (h.p • p.coeff) X := by
  simp [diffAt,Pattern.coeff,Pattern.cross,dot];ring

theorem liftingAt_linear (c : ℤ) (p : Pattern) (h : Arm) (j : ℤ) (x X : Point) :
    liftingAt p h j (c • x) X = dot (c • normalZ p h j) x + dot (normalX p h j) X := by
  simp [liftingAt,diffAt,normalZ,normalX,Pattern.coeff,cofactor,Pattern.offsets,
    Pattern.cross,dot,det];ring

variable [NeZero M₀]

theorem feeX (hd : t ∣ (M₀:ℤ)) (α : Point) : Fee M₀ (fun _ X => t ∣ dot α X) 1 :=
  Fee.linear (α := 0) (β := α) hd (fun _ _ => by simp [dot])

theorem feeZ (hd : t ∣ (M₀:ℤ)) (c : ℤ) (α : Point) :
    Fee M₀ (fun x _ => t ∣ dot α (c • x)) 1 :=
  Fee.linear (α := c • α) (β := 0) hd (fun _ _ => by simp [dot];ring)

theorem feeS (hd : t ∣ (M₀:ℤ)) (p : Pattern) : Fee M₀ (fun _ X => t ∣ p.cross X) 1 :=
  (feeX hd p.coeff).congr (by simp only [coeff_cross,implies_true])

theorem feeT (hd : t ∣ (M₀:ℤ)) (p : Pattern) (c : ℤ) :
    Fee M₀ (fun x _ => t ∣ p.cross (c • x)) 1 :=
  (feeZ hd c p.coeff).congr (by simp only [coeff_cross,implies_true])

theorem fee_avoid (hd : d*q ∣ (M₀:ℤ)) (hh : π₁.minor*q ∣ (M₀:ℤ)) (c : ℤ) :
    Fee M₀ (fun x X => avoided π₁ d q (c • x) X) 4 := by
  rw [show (4:ℝ) = (1+1)*(1+1) by norm_num]
  exact (feeS hd π₁).neg.both (feeT hh π₁ c).neg

theorem fee_lift (hd : d*v₁.r*(π₁.g*π₁.ell) ∣ (M₀:ℤ))
    (hh : d*v₁.r*(π₁.g*v₁.p) ∣ (M₀:ℤ)) (c : ℤ) :
    Fee M₀ (fun x X => lifted π₁ d v₁ (c • x) X) 1 := by
  simpa only [lifted,one_mul] using (Fee.linear hd (liftingAt_linear c π₁ v₁ v₁.j)).both
    (Fee.linear hh (liftingAt_linear c π₁ v₁ v₁.k))

end
end
end Collisions.Bilinear
