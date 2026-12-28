module

public import MixedCube.ActiveShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # A unit-stable active set supporting the actual periodic weight -/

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


def usefulAt (θ : Packet) (x : Point) :=
  Visible x θ.d ∧ Active θ.c θ.d x θ.tags.1 ∧ Active θ.c θ.d x θ.tags.2

def residues (θ : Packet) (m : ℕ) [NeZero m] : Finset (Residue m) :=
  univ.filter fun a => ∀ (v : (ZMod m)ˣ) (x : Point),
    red m x = v.val • a → usefulAt θ x

theorem seen.active (h₁ : seen w G R d π₁) (hi : Integral π₁ d (c • x) X) :
    Active c d x π₁ := by
  rw [active_iff,Accepts,coeff_cross]
  have hh : π₁.ell*d ∣ π₁.cross (c • x) := h₁.factor ▸ hi.t
  exact ⟨dvd_of_mul_left_dvd hh,dvd_of_mul_right_dvd hh,dvd_of_mul_left_dvd hi.y,
    dvd_of_mul_left_dvd hi.y'⟩

variable [NeZero M₀]

theorem PeriodFor.shift (h₆ : PeriodFor M₀ π₁ d f₁)
    (he : red M₀ y = v₀.val • red M₀ x) (hi : Active c d x π₁) :
    Active c d y π₁ := by
  rw [active_iff] at hi ⊢
  have hh := orbit_scaled he c
  exact ⟨orbit_divides hh h₆.basic hi.1,orbit_divides hh (dvd_of_mul_left_dvd h₆.mid) hi.2.1,
    orbit_divides hh (dvd_of_mul_left_dvd h₆.pS) hi.2.2.1,
    orbit_divides hh (dvd_of_mul_left_dvd h₆.qS) hi.2.2.2⟩

theorem stable_residues (θ : Packet) : stable (residues θ M₀) := by
  intro u a ha
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro v x hx
  exact (mem_filter.mp ha).2 (v*u) x (by rw [hx,Units.val_mul,mul_smul])

theorem residues_valid (hi : red M₀ x ∈ residues θ M₀) : usefulAt θ x :=
  (mem_filter.mp hi).2 1 x (by simp)

theorem supported_residues (h₃ : Present w G R θ) (hm : M₀ = period θ φ)
    (hx : primitive x) (hw : weightW θ φ x X ≠ 0) : red M₀ x ∈ residues θ M₀ := by
  have hc : checks θ φ x X := by
    by_contra he
    exact hw (by simp [weightW,indicator,he])
  have ha := h₃.left.active hc.1.1
  have hb := h₃.right.active hc.2.1
  subst M₀
  obtain ⟨h₁,h₂⟩ := period_both θ φ
  exact mem_filter.mpr ⟨mem_univ _,fun _ _ he =>
    ⟨orbit_visible he h₁.basic hx,h₁.shift he ha,h₂.shift he hb⟩⟩

end
end
end Collisions.Bilinear
