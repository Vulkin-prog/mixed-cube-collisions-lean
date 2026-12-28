module

public import MixedCube.CongruenceFee
public import MixedCube.JointCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Visible primitive columns and congruences on a unit orbit -/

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


variable [NeZero M₀]

theorem orbit_dot (he : red M₀ y = v₀.val • red M₀ x) (A : Point) :
    (dot A y:ℤ) ≡ (v₀.val.val:ℤ)*dot A x [ZMOD (M₀:ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,
    ← red_dot,← red_dot,he]
  simp [dot];ring

theorem orbit_divides (he : red M₀ y = v₀.val • red M₀ x) (hd : t ∣ (M₀:ℤ))
    (hf : t ∣ dot A x) : t ∣ dot A y := by
  have hh := Int.modEq_iff_dvd.mp (orbit_dot he A)
  exact (dvd_sub_right (dvd_mul_of_dvd_right hf _)).mp (dvd_trans hd hh)

theorem orbit_visible (he : red M₀ y = v₀.val • red M₀ x) (hd : d ∣ (M₀:ℤ))
    (hx : primitive x) : Visible y d := by
  obtain ⟨i,j,h⟩ := hx
  have hi : ((v₀⁻¹).val.val:ℤ)*dot (i,j) y ≡ 1 [ZMOD (M₀:ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_natCast,
      ZMod.natCast_zmod_val,Int.cast_one,← red_dot,he]
    rw [show dot (red M₀ (i,j)) (v₀.val • red M₀ x) =
        v₀.val * dot (red M₀ (i,j)) (red M₀ x) by simp [dot];ring,
      ← mul_assoc,Units.inv_mul,one_mul,red_dot]
    change ((i*x.1+j*x.2:ℤ):ZMod M₀) = 1
    rw [h,Int.cast_one]
  obtain ⟨k,hk⟩ := dvd_trans hd (Int.modEq_iff_dvd.mp hi)
  refine ⟨(v₀⁻¹).val.val*i,(v₀⁻¹).val.val*j,k,?_⟩
  simp only [dot] at hk
  linear_combination -hk

omit [NeZero M₀] in
theorem orbit_scaled (he : red M₀ y = v₀.val • red M₀ x) (c : ℤ) :
    red M₀ (c • y) = v₀.val • red M₀ (c • x) := by
  rw [red_zsmul,red_zsmul,he,smul_comm]

omit [NeZero M₀] in
theorem active_iff : Active c d x π₁ ↔
    d ∣ dot π₁.coeff (c • x) ∧ Accepts π₁ (c • x) := by
  rw [Active,coeff_cross,show π₁.cross (c • x) = -(c*det π₁.ratios x) by
    simp [Pattern.cross,Pattern.ratios,det];ring,dvd_neg]

end
end
end Collisions.Bilinear
