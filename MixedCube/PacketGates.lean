module

public import MixedCube.FrameWalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # A single region of at most thirty-two gates for each packet -/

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

variable {v₀ : (ZMod M₀)ˣ} {τ : Residue M₀} {E₀ : Finset (Residue M₀)}

variable {Q₁ Q₂ : Quad p₀} {i i₁₀ : Fin 4} {e₁₀ : Equiv.Perm (Fin 4)}

variable {Γ Γ₁ Γ₂ : Finset Gate} {gate₀ : Gate} {F₂₀ : Tube}
  {P₁ P₂ P₃ : Point → Point → Prop} {b₅ b₆ b₇ : ℕ}


structure Encloses (w : Stage) (θ : Packet) (Γ : Finset Gate) : Prop where
  limited : Limited w Γ 32
  subset : walls w θ ⊆ Γ
  iff_windows : ∀ x X, held θ θ.tags.1 x X → held θ θ.tags.2 x X →
    (inRegion Γ x X ↔
      Windows w θ.tags.1 θ.signs.1 (θ.Z₀ x) X (θ.one x X) ∧
      Windows w θ.tags.2 θ.signs.2 (θ.Z₀ x) X (θ.two x X))

theorem first_positive (hw : wall w (θ.Z₀ x) X) : 0 < x.1 := by
  have hh : 0 < (((θ.c:ℤ)*x.1:ℤ):ℝ) :=
    (div_pos (mul_pos w.lp w.mp) (by norm_num : (0:ℝ) < 4)).trans_le hw.1.1
  exact pos_of_mul_pos_right (Int.cast_pos.mp hh) (Int.natCast_nonneg _)

theorem Present.gates (h₃ : Present w G R θ) (h₀ : Band w G R J) :
    ∃ Γ, Encloses w θ Γ := by
  obtain ⟨Γ₁,h₁,h₁'⟩ := h₃.left.gates h₀ h₃ θ.signs.1
  obtain ⟨Γ₂,h₂,h₂'⟩ := h₃.right.gates h₀ h₃ θ.signs.2
  refine ⟨_,⟨(h₃.limited h₀).join (h₁.join h₂),subset_union_left,?_⟩⟩
  intro x X hx hy
  rw [show inRegion (walls w θ ∪ (Γ₁ ∪ Γ₂)) x X ↔
    0 < x.1 ∧ accepts (walls w θ ∪ (Γ₁ ∪ Γ₂)) x X from Iff.rfl,
    accepts_join,accepts_join,walls_iff,h₁' _ _ hx,h₂' _ _ hy,windows_iff,windows_iff]
  exact ⟨fun ⟨_,a,b,c⟩ => ⟨⟨a,b⟩,a,c⟩,
    fun ⟨⟨a,b⟩,_,c⟩ => ⟨first_positive a,a,b,c⟩⟩

end
end
end Collisions.Bilinear
