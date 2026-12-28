module

public import MixedCube.ActiveDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Signed rational rows without squaring their heights -/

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


def orientRow (A : Point) (d : ℤ) := if d < 0 then -A else A

def axisForm (A : Point) (d : ℤ) (hd : d ≠ 0) : Form :=
  ⟨orientRow A d,d.natAbs,Int.natAbs_pos.mpr hd⟩

theorem form_size (A : Point) (hd : d ≠ 0) :
    size (axisForm A d hd).num = size A := by
  by_cases hn : d < 0 <;> simp [size,axisForm,orientRow,hn]

theorem form_det (A B : Point) (hd : d ≠ 0) (he : e ≠ 0) :
    det (axisForm A d hd).num (axisForm B e he).num = 0 ↔ det A B = 0 := by
  have hh (A B : Point) : det (-A) B = -(det A B) := by simp [det];ring
  have hh' (A B : Point) : det A (-B) = -(det A B) := by simp [det];ring
  by_cases hn : d < 0 <;> by_cases hp : e < 0 <;>
    simp only [axisForm,orientRow,hn,hp,ite_true,ite_false,hh,hh',neg_eq_zero]

theorem form_value (hd : d ≠ 0) (hh : dot A x = d*t) :
    (axisForm A d hd).value x = t := by
  have he : dot (orientRow A d) x = t*(d.natAbs:ℤ) := by
    rw [Int.natCast_natAbs,orientRow]
    split
    next hn =>
      rw [abs_of_neg hn,show dot (-A) x = -dot A x by simp [dot];ring,hh];ring
    next hn => rw [abs_of_nonneg (not_lt.mp hn),hh,mul_comm]
  rw [Form.value,div_eq_iff (by have := (axisForm A d hd).positive;positivity)]
  change ((dot (orientRow A d) x:ℤ):ℚ) = (t:ℚ)*d.natAbs
  rw [he,Int.cast_mul,Int.cast_natCast]

theorem form_read {F₀ : ZMod p₀ → ℂ} (hd : d ≠ 0) (hh : dot A x = d*t) :
    (axisForm A d hd).read F₀ (dot (axisForm A d hd).num x) =
    if 2*|t| < (p₀:ℤ) then F₀ t else 0 :=
  Form.read_integer _ _ (form_value hd hh)

end
end
end Collisions.Bilinear
