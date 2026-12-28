module

public import MixedCube.LinearRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Divisibility of the common period by every test modulus -/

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


namespace PeriodFor
variable (h₆ : PeriodFor M₀ π₁ d f₁) (h₁ : seen w G R d π₁)
include h₆

theorem basic : d ∣ (M₀:ℤ) := dvd_of_mul_right_dvd h₆

include h₁ in
theorem dl : π₁.minor ∣ (M₀:ℤ) := by
  refine dvd_trans ⟨π₁.g*π₁.ell*π₁.left.r*π₁.right.r*π₁.left.p*π₁.right.p*(f₁.1:ℤ)*(f₁.2:ℤ),?_⟩ h₆
  rw [h₁.factor]
  unfold stretch kernel
  ring

theorem nl : d*π₁.left.r ∣ (M₀:ℤ) := by
  refine dvd_trans ⟨π₁.g*π₁.ell*π₁.ell*π₁.right.r*π₁.left.p*π₁.right.p*(f₁.1:ℤ)*(f₁.2:ℤ),?_⟩ h₆
  unfold stretch kernel
  ring

theorem nr : d*π₁.right.r ∣ (M₀:ℤ) := by
  refine dvd_trans ⟨π₁.g*π₁.ell*π₁.ell*π₁.left.r*π₁.left.p*π₁.right.p*(f₁.1:ℤ)*(f₁.2:ℤ),?_⟩ h₆
  unfold stretch kernel
  ring

include h₁ in
theorem yl : π₁.minor*π₁.left.p ∣ (M₀:ℤ) := by
  refine dvd_trans ⟨π₁.g*π₁.ell*π₁.left.r*π₁.right.r*π₁.right.p*(f₁.1:ℤ)*(f₁.2:ℤ),?_⟩ h₆
  rw [h₁.factor]
  unfold stretch kernel
  ring

include h₁ in
theorem yr : π₁.minor*π₁.right.p ∣ (M₀:ℤ) := by
  refine dvd_trans ⟨π₁.g*π₁.ell*π₁.left.r*π₁.right.r*π₁.left.p*(f₁.1:ℤ)*(f₁.2:ℤ),?_⟩ h₆
  rw [h₁.factor]
  unfold stretch kernel
  ring

theorem fs : d*(f₁.1:ℤ) ∣ (M₀:ℤ) := by
  refine dvd_trans ⟨π₁.g*π₁.ell*π₁.ell*π₁.left.r*π₁.right.r*π₁.left.p*π₁.right.p*(f₁.2:ℤ),?_⟩ h₆
  unfold stretch kernel
  ring

include h₁ in
theorem ft : π₁.minor*(f₁.2:ℤ) ∣ (M₀:ℤ) := by
  refine dvd_trans ⟨π₁.g*π₁.ell*π₁.left.r*π₁.right.r*π₁.left.p*π₁.right.p*(f₁.1:ℤ),?_⟩ h₆
  rw [h₁.factor]
  unfold stretch kernel
  ring

theorem mid : d*π₁.ell ∣ (M₀:ℤ) := by
  refine dvd_trans ⟨π₁.g*π₁.ell*π₁.left.r*π₁.right.r*π₁.left.p*π₁.right.p*(f₁.1:ℤ)*(f₁.2:ℤ),?_⟩ h₆
  unfold stretch kernel
  ring

include h₁ in
theorem midT : π₁.minor*π₁.ell ∣ (M₀:ℤ) := by
  refine dvd_trans ⟨π₁.g*π₁.left.r*π₁.right.r*π₁.left.p*π₁.right.p*(f₁.1:ℤ)*(f₁.2:ℤ),?_⟩ h₆
  rw [h₁.factor]
  unfold stretch kernel
  ring

theorem pS : d*π₁.left.p ∣ (M₀:ℤ) := by
  refine dvd_trans ⟨π₁.g*π₁.ell*π₁.ell*π₁.left.r*π₁.right.r*π₁.right.p*(f₁.1:ℤ)*(f₁.2:ℤ),?_⟩ h₆
  unfold stretch kernel
  ring

theorem qS : d*π₁.right.p ∣ (M₀:ℤ) := by
  refine dvd_trans ⟨π₁.g*π₁.ell*π₁.ell*π₁.left.r*π₁.right.r*π₁.left.p*(f₁.1:ℤ)*(f₁.2:ℤ),?_⟩ h₆
  unfold stretch kernel
  ring

theorem liftL : d*π₁.left.r*(π₁.g*π₁.ell) ∣ (M₀:ℤ) := by
  refine dvd_trans ⟨π₁.ell*π₁.right.r*π₁.left.p*π₁.right.p*(f₁.1:ℤ)*(f₁.2:ℤ),?_⟩ h₆
  unfold stretch kernel
  ring

theorem liftP : d*π₁.left.r*(π₁.g*π₁.left.p) ∣ (M₀:ℤ) := by
  refine dvd_trans ⟨π₁.ell*π₁.ell*π₁.right.r*π₁.right.p*(f₁.1:ℤ)*(f₁.2:ℤ),?_⟩ h₆
  unfold stretch kernel
  ring

theorem liftR : d*π₁.right.r*(π₁.g*π₁.ell) ∣ (M₀:ℤ) := by
  refine dvd_trans ⟨π₁.ell*π₁.left.r*π₁.left.p*π₁.right.p*(f₁.1:ℤ)*(f₁.2:ℤ),?_⟩ h₆
  unfold stretch kernel
  ring

theorem liftQ : d*π₁.right.r*(π₁.g*π₁.right.p) ∣ (M₀:ℤ) := by
  refine dvd_trans ⟨π₁.ell*π₁.ell*π₁.left.r*π₁.left.p*(f₁.1:ℤ)*(f₁.2:ℤ),?_⟩ h₆
  unfold stretch kernel
  ring

end PeriodFor

end
end
end Collisions.Bilinear
