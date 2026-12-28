module

public import MixedCube.RowRebuild
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Lifting the matrix conditions to the two original rows -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column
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

namespace Determined
variable (h₁ : Determined w π₁ d η₁ Z X v₄) (h₂ : seen w G R d π₁)
include h₁ h₂


theorem left : Rebuild w G R π₁.g π₁.ell π₁.left v₄ Z.1 X.1 v₄.n.1 v₄.y.1 := by
  refine ⟨?_,h₁.cop,h₁.arith.middle,h₁.arith.left,h₁.window.q,h₁.window.q',
    ⟨h₁.window.lower,h₁.window.upper⟩,h₂.bezout h₁.read h₁.det_eq,
    (h₂.inverse_n h₁.read).1,h₁.window.n,h₁.window.m,h₁.support.1,
    (h₂.inverse_X h₁.read).1,(h₂.inverse_y h₁.read).1,(h₂.inverse_Z h₁.read).1,h₁.window.b,
    (orient_iff.mp h₁.window.side).1,h₁.arith.lift⟩
  obtain ⟨z,hz,_,rfl⟩ := h₂
  exact ⟨_,hz.left,rfl,rfl,rfl⟩

theorem right : Rebuild w G R π₁.g π₁.ell π₁.right v₄ Z.2 X.2 v₄.n.2 v₄.y.2 := by
  refine ⟨?_,h₁.cop,h₁.arith.middle,h₁.arith.right,h₁.window.q,h₁.window.q',
    ⟨h₁.window.lower,h₁.window.upper⟩,h₂.bezout h₁.read h₁.det_eq,
    (h₂.inverse_n h₁.read).2,h₁.window.n',h₁.window.m',h₁.support.2,
    (h₂.inverse_X h₁.read).2,(h₂.inverse_y h₁.read).2,(h₂.inverse_Z h₁.read).2,h₁.window.b',
    (orient_iff.mp h₁.window.side').1,h₁.arith.lift'⟩
  obtain ⟨z,hz,_,rfl⟩ := h₂
  exact ⟨_,hz.right,hz.g_eq,hz.l_eq,rfl⟩

theorem nonzero :
    π₁.right.r*π₁.left.p*v₄.y.1-π₁.left.r*π₁.right.p*v₄.y.2 ≠ 0 := by
  have hh := h₂.independent
  rw [row_det] at hh
  intro he
  apply right_ne_zero_of_mul hh
  apply mul_right_cancel₀ (h₁.left h₂).tp.ne'
  rw [zero_mul]
  linear_combination he - π₁.right.r*(h₂.inverse_y h₁.read).1 +
    π₁.left.r*(h₂.inverse_y h₁.read).2

end Determined

end
end
end Collisions.Bilinear
