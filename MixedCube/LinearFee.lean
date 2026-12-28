module

public import MixedCube.PeriodBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Fourier mass of conjunctions of linear tests on pairs of columns -/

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


def indicator (S : Point → Point → Prop) (x X : Point) : ℂ := if S x X then 1 else 0

def Fee (m : ℕ) [NeZero m] (S : Point → Point → Prop) (B : ℝ) :=
  Fourier m (indicator S) B

variable [NeZero M₀]

theorem Fee.congr (hh : Fee M₀ S₀ L) (he : ∀ x X, S₀ x X ↔ T₀ x X) :
    Fee M₀ T₀ L := by
  rwa [show T₀ = S₀ from funext fun x => funext fun X => propext (he x X).symm]

theorem Fee.both (hh : Fee M₀ S₀ L) (hk : Fee M₀ T₀ H) :
    Fee M₀ (fun x X => S₀ x X ∧ T₀ x X) (L*H) := by
  have he : indicator (fun x X => S₀ x X ∧ T₀ x X) = indicator S₀ * indicator T₀ := by
    funext x X
    by_cases h : S₀ x X <;> simp [h,indicator]
  unfold Fee
  rw [he];exact Fourier.mul hh hk

theorem Fee.neg (hh : Fee M₀ S₀ L) :
    Fee M₀ (fun x X => ¬ S₀ x X) (1+L) := by
  have he : indicator (fun x X => ¬ S₀ x X) =
      (fun (_ _ : Point) => (1:ℂ)) - indicator S₀ := by
    funext x X
    by_cases h : S₀ x X <;> simp [h,indicator]
  unfold Fee
  rw [he];exact Fourier.sub (Fourier.const M₀ (norm_one (α := ℂ)).le) hh

theorem Fee.linear {f : Point → Point → ℤ} (hd : t ∣ (M₀:ℤ))
    (hf : ∀ x X, f x X = dot α x + dot β X) :
    Fee M₀ (fun x X => t ∣ f x X) 1 := by
  have he : indicator (fun x X => t ∣ f x X) =
      fun x X => if t ∣ dot α x + dot β X then 1 else 0 := by
    funext x X
    simp only [indicator,hf]
  unfold Fee;rw [he];exact Fourier.dvd hd α β

theorem indicator_le (S : Point → Point → Prop) (x X : Point) :
    ‖indicator S x X‖ ≤ 1 := by unfold indicator;split <;> simp

end
end
end Collisions.Bilinear
