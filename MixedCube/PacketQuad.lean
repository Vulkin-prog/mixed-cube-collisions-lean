module

public import MixedCube.PacketForms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # The two Gowers factors for a valid ordering -/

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


variable [NeZero p₀]

def family (F : ℤ → ℂ) (p : ℕ) : Fin 4 → ZMod p → ℂ :=
  ![star (cycle p F),cycle p F,cycle p F,star (cycle p F)]

namespace Uniform
variable (h₇ : Uniform w p₀ F)
include h₇

theorem family_unit (i : Fin 4) (x : ZMod p₀) :
    ‖family F p₀ i x‖ ≤ 1 := by
  fin_cases i <;> simpa [family] using h₇.unit x

theorem family_arc (i : Fin 4) : Zero.smallArc (family F p₀ i) := by
  have hh : Zero.smallArc (star (cycle p₀ F)) :=
    fun z hz => h₇.arc z (fun he => hz (by simp [he]))
  fin_cases i
  · exact hh
  · exact h₇.arc
  · exact h₇.arc
  exact hh

theorem family_small (i : Fin 4) :
    gowersNorm 3 (family F p₀ i) ≤ w.x^10/w.L^10 := by
  fin_cases i <;> simpa [family,star_three] using h₇.small

end Uniform

namespace Present
variable (h₃ : Present w G R θ) (h₇ : Uniform w p₀ F)
include h₃ h₇

def quad (e : Equiv.Perm (Fin 4)) : Quad p₀ :=
  ⟨h₃.forms ∘ e,family F p₀ ∘ e,fun i => h₇.family_unit (e i)⟩

theorem rows_ready [Fact p₀.Prime] (h₀ : Band w G R J)
    (he : firstTwo (fun i => (h₃.forms (e₁₀ i)).num)) :
    RowsReady (h₃.quad h₇ e₁₀) w.L (w.x^10) := by
  refine ⟨fun i => (h₃.forms_bound h₀ (e₁₀ i)).1,
    fun i => (h₃.forms_bound h₀ (e₁₀ i)).2,he,fun i _ => h₇.family_arc (e₁₀ i),?_⟩
  have := w.lp
  exact (mul_le_mul (h₇.family_small (e₁₀ 0)) (h₇.family_small (e₁₀ 1))
    (gowersNorm_nonneg 2 _) (by positivity)).trans_eq (by ring)

theorem quad_product (e : Equiv.Perm (Fin 4)) (x : Point) :
    (h₃.quad h₇ e).weight x =
    ∏ i : Fin 4, (h₃.forms i).read (family F p₀ i) (dot (h₃.forms i).num x) :=
  Equiv.prod_comp e (fun i => (h₃.forms i).read (family F p₀ i) (dot (h₃.forms i).num x))

theorem quad_eval (e : Equiv.Perm (Fin 4)) (ha : Integral θ.tags.1 θ.d (θ.Z₀ x) X)
    (hb : Integral θ.tags.2 θ.d (θ.Z₀ x) X) :
    ((h₃.quad h₇ e).multiple θ.c).weight x = θ.weight F (x,X) := by
  rw [Quad.multiple_eq,h₃.quad_product h₇,Fin.prod_univ_four]
  have h₁ := h₇.read_conj h₃.left.left_den ha.reads.y
  have h₂ := h₇.read h₃.left.right_den ha.reads.y'
  have h₄ := h₇.read h₃.right.left_den hb.reads.y
  have h₅ := h₇.read_conj h₃.right.right_den hb.reads.y'
  rw [show θ.weight F (x,X) =
        conj (F (θ.one x X).y.1)*F (θ.one x X).y.2 *
          F (θ.two x X).y.1 * conj (F (θ.two x X).y.2) by
        simp only [Packet.weight,Packet.eval,map_mul,starRingEnd_self_apply,mul_assoc]]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) h₁ h₂) h₄) h₅

end Present

end
end
end Collisions.Bilinear
