module

public import MixedCube.SelectFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # Both savings for each packet, including the Möbius cost -/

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

namespace Present
variable (h₃ : Present w G R θ)
include h₃


variable [Fact p₀.Prime] (h₇ : Uniform w p₀ F) (h₀ : Band w G R J)
include h₀ h₇

theorem short_estimate (hf : shortList w φ) [NeZero (period θ φ)] :
    ‖∑ z ∈ selected w θ φ, θ.weight F z‖ ≤
      w.x^1130*savings w.Y w.L w.M θ.c (residues θ (period θ φ)) := by
  obtain ⟨Γ,h₂⟩ := h₃.gates h₀
  obtain ⟨e,he⟩ := h₃.forms_order
  have hh : Fourier (period θ φ) (weightW θ φ) ((w.x^10)^100) := by
    refine (h₃.mass φ).mono ?_
    have ht := le_self_pow₀ w.xone (by decide : 10*100 ≠ 0)
    rw [← pow_mul];linarith [w.large]
  rw [h₃.selected_eq h₇ h₀ h₂ e]
  have hu := determinant_saving w.reserve (h₃.feasible h₇ h₀ h₂ hf he)
    (stable_residues θ) (fun _ hx hn _ _ => by
      by_contra ht
      exact hn (supported_residues h₃ rfl hx ht)) hh (indicator_le _)
  rw [← pow_mul] at hu
  exact hu

theorem select_estimate (hφ : φ ∈ ds₄ w.a) :
    ∃ (m : ℕ) (E : Finset (Residue m)), Certified w θ m E ∧
      ‖∑ z ∈ selected w θ φ, θ.weight F z‖ ≤ w.x^1130*savings w.Y w.L w.M θ.c E := by
  by_cases hf : shortList w φ
  · have : NeZero (period θ φ) := ⟨(h₃.period_pos hφ).ne'⟩
    exact ⟨_,_,h₃.certified h₀ hf,h₃.short_estimate h₇ h₀ hf⟩
  refine ⟨1,∅,⟨by decide,by simpa using w.yone,by simp⟩,
    (h₃.long h₇.control hf).trans ?_⟩
  simp only [savings,Column.density,card_empty,Nat.cast_zero,zero_div,mul_zero,add_zero]
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  rw [mul_div_assoc]
  gcongr
  · exact w.xone
  · decide
  · exact w.lone
  · decide

theorem estimate :
    ∃ (m : ℕ) (E : Finset (Residue m)), Certified w θ m E ∧
      ‖∑ z ∈ bundle w G R θ, cost F z‖ ≤
        |(θ.d:ℝ)| * w.x^1134*savings w.Y w.L w.M θ.c E := by
  obtain ⟨φ,hφ,hp⟩ := dominant w θ F
  obtain ⟨m,E,hh,hu⟩ := h₃.select_estimate h₇ h₀ hφ
  refine ⟨m,E,hh,?_⟩
  rw [h₃.bundle_sum,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_abs]
  exact (mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left hu
    (by positivity))) (abs_nonneg _)).trans_eq (by ring)

end Present

end
end
end Collisions.Bilinear
