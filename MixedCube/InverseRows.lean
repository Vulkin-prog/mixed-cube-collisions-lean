module

public import MixedCube.RestoreArms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # An exact inverse to the column parametrisation -/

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


def reassemble (p : Pattern) (X : Point) (v : Values) : Double :=
  (restore p.g p.ell p.left v X.1 v.n.1 v.y.1, restore p.g p.ell p.right v X.2 v.n.2 v.y.2)

namespace Determined
variable (h₁ : Determined w π₁ d η₁ Z X v₄) (h₂ : seen w G R d π₁)
include h₁ h₂

theorem live : Live w G R (reassemble π₁ X v₄) := by
  refine ⟨(h₁.left h₂).result,(h₁.right h₂).result,rfl,?_,?_,?_⟩
  · have hh := h₁.nonzero h₂
    obtain ⟨z,hz,_,rfl⟩ := h₂
    rintro (he|he|he)
    · exact hz.different he.symm
    · exact hz.active.1 (Or.inr (Or.inl he))
    exact hh he
  · have hh := h₁.nonzero h₂
    obtain ⟨z,hz,_,rfl⟩ := h₂
    rintro (he|he|he)
    · exact hz.different he
    · exact hz.active.2.1 (Or.inr (Or.inl he))
    exact hh (sub_eq_zero.mpr (sub_eq_zero.mp he).symm)
  exact ne_of_eq_of_ne h₁.read.s (mul_ne_zero h₂.dne (h₁.left h₂).sp.ne')

theorem minor_eq : minor (reassemble π₁ X v₄) = d := by
  change π₁.cross X / v₄.s = d
  rw [h₁.read.s,Int.mul_ediv_cancel _ (h₁.left h₂).sp.ne']

theorem col_eq : Zcol w (reassemble π₁ X v₄) = Z :=
  Prod.ext (h₁.left h₂).b_eq (h₁.right h₂).b_eq

theorem tag_eq : pairTag w (reassemble π₁ X v₄) = π₁ :=
  Pattern.ext rfl rfl (h₁.left h₂).arm (h₁.right h₂).arm

theorem side_eq : bearing w (reassemble π₁ X v₄) = η₁ := by
  simp only [bearing,reassemble,(h₁.left h₂).b_eq,(h₁.right h₂).b_eq]
  exact Prod.ext (orient_iff.mp h₁.window.side).2 (orient_iff.mp h₁.window.side').2

theorem code_eq : code w (reassemble π₁ X v₄) = ⟨X,Z,d⟩ :=
  Code.mk.injEq .. |>.mpr ⟨rfl,h₁.col_eq h₂,h₁.minor_eq h₂⟩

end Determined

theorem Live.inverse (h₁ : Live w G R z₃) :
    reassemble (pairTag w z₃) (Xcol z₃) (mark z₃ w) = z₃ :=
  (h₁.determined.live h₁.seen_tag).recover h₁ (h₁.determined.code_eq h₁.seen_tag)
    (h₁.determined.tag_eq h₁.seen_tag)

end
end
end Collisions.Bilinear
