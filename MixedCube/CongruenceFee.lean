module

public import MixedCube.PeriodFactors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # An absolute bound of 4096 for the periodic Fourier mass -/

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
variable [NeZero M₀] (h₆ : PeriodFor M₀ π₁ d f₁) (h₁ : seen w G R d π₁)
include h₆ h₁

theorem integral_fee (c : ℤ) :
    Fee M₀ (fun x X => Integral π₁ d (c • x) X) 1 := by
  have hh := (feeS h₆.basic π₁).both ((feeX h₆.basic (cofactor π₁)).both
    ((feeT (h₆.dl h₁) π₁ c).both ((feeZ (h₆.dl h₁) c (cofactor π₁)).both
    ((Fee.linear h₆.nl (diffAt_linear c π₁ π₁.left)).both
    ((Fee.linear h₆.nr (diffAt_linear c π₁ π₁.right)).both
    ((feeZ (h₆.yl h₁) c π₁.first).both (feeZ (h₆.yr h₁) c π₁.last)))))))
  simp only [one_mul,cofactor_det] at hh
  refine hh.congr ?_
  intro x X
  exact ⟨fun ⟨a,b,c,d,e,f,g,h⟩ => ⟨a,b,c,d,e,f,g,h⟩,
    fun h => ⟨h.s,h.v,h.t,h.u,h.n,h.n',h.y,h.y'⟩⟩

theorem fees (c : ℤ) :
    Fee M₀ (fun x X => congruences π₁ d f₁ (c • x) X) 64 := by
  have hf := (feeS h₆.fs π₁).both (feeT (h₆.ft h₁) π₁ c)
  have he := (h₆.integral_fee h₁ c).both (hf.both
    ((fee_avoid h₆.mid (h₆.midT h₁) c).both
    ((fee_avoid h₆.pS (h₆.yl h₁) c).both ((fee_avoid h₆.qS (h₆.yr h₁) c).both
    ((fee_lift h₆.liftL h₆.liftP c).both (fee_lift h₆.liftR h₆.liftQ c))))))
  rw [show (64:ℝ) = 1*((1*1)*(4*(4*(4*(1*1))))) by norm_num]
  exact he

end PeriodFor

def checks (θ : Packet) (φ : (ℕ × ℕ) × (ℕ × ℕ)) (x X : Point) :=
  congruences θ.tags.1 θ.d φ.1 (θ.Z₀ x) X ∧ congruences θ.tags.2 θ.d φ.2 (θ.Z₀ x) X
def weightW (θ : Packet) (φ : (ℕ × ℕ) × (ℕ × ℕ)) := indicator (checks θ φ)

theorem Present.mass (h₃ : Present w G R θ) (φ : (ℕ × ℕ) × (ℕ × ℕ)) [NeZero (period θ φ)] :
    Fourier (period θ φ) (weightW θ φ) 4096 := by
  have hh := period_both θ φ
  rw [show (4096:ℝ) = 64*64 by norm_num]
  exact (hh.1.fees h₃.left θ.c).both (hh.2.fees h₃.right θ.c)

end
end
end Collisions.Bilinear
