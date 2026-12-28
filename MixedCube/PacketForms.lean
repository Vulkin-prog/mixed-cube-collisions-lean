module

public import MixedCube.IsolatedRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # The four signed forms of a fixed packet -/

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


namespace seen
variable (h₁ : seen w G R d π₁)
include h₁

theorem primes : π₁.left.p ∈ w.pool ∧ π₁.right.p ∈ w.pool := by
  obtain ⟨_,hz,_,rfl⟩ := h₁
  exact ⟨hz.fst.p,hz.snd.p⟩

theorem left_den : π₁.minor*π₁.left.p ≠ 0 :=
  mul_ne_zero h₁.den (Stage.pool_pos h₁.primes.1).ne'
theorem right_den : π₁.minor*π₁.right.p ≠ 0 :=
  mul_ne_zero h₁.den (Stage.pool_pos h₁.primes.2).ne'

def firstForm := axisForm π₁.first _ h₁.left_den
def lastForm := axisForm π₁.last _ h₁.right_den

theorem first_bounds (h₀ : Band w G R J) :
    size h₁.firstForm.num ≤ w.L^4 ∧ (h₁.firstForm.den:ℝ) ≤ w.L^4 := by
  unfold firstForm
  rw [form_size]
  refine ⟨(h₁.short_num h₀).1,?_⟩
  simpa [axisForm] using h₁.short_den h₀ h₁.primes.1

theorem last_bounds (h₀ : Band w G R J) :
    size h₁.lastForm.num ≤ w.L^4 ∧ (h₁.lastForm.den:ℝ) ≤ w.L^4 := by
  unfold lastForm
  rw [form_size]
  refine ⟨(h₁.short_num h₀).2,?_⟩
  simpa [axisForm] using h₁.short_den h₀ h₁.primes.2

end seen

namespace Present
variable (h₃ : Present w G R θ)
include h₃

def forms : Fin 4 → Form :=
  ![h₃.left.firstForm,h₃.left.lastForm,h₃.right.firstForm,h₃.right.lastForm]

theorem forms_bound (h₀ : Band w G R J) (i : Fin 4) :
    size (h₃.forms i).num ≤ w.L^4 ∧ ((h₃.forms i).den:ℝ) ≤ w.L^4 := by
  fin_cases i
  · exact h₃.left.first_bounds h₀
  · exact h₃.left.last_bounds h₀
  · exact h₃.right.first_bounds h₀
  exact h₃.right.last_bounds h₀

theorem forms_order :
    ∃ e : Equiv.Perm (Fin 4), firstTwo (fun i => (h₃.forms (e i)).num) := by
  let f (i) := (h₃.forms i).num
  have ha : det (f 0) (f 1) ≠ 0 :=
    mt (form_det _ _ h₃.left.left_den h₃.left.right_den).mp h₃.left.independent
  have hb : det (f 2) (f 3) ≠ 0 :=
    mt (form_det _ _ h₃.right.left_den h₃.right.right_den).mp h₃.right.independent
  have he (A B : Point) (h : det A B ≠ 0) : A ≠ 0 := fun hz => h (by simp [hz,det])
  refine reorder f ?_ ha hb ?_ ?_
  · intro i
    fin_cases i
    · exact he _ _ ha
    · exact he _ _ (turn ha)
    · exact he _ _ hb
    exact he _ _ (turn hb)
  · rintro ⟨hx,hy⟩
    exact h₃.distinct (Or.inl ⟨(form_det _ _ h₃.left.left_den h₃.right.left_den).mp hx,
      (form_det _ _ h₃.left.right_den h₃.right.right_den).mp hy⟩)
  rintro ⟨hx,hy⟩
  exact h₃.distinct (Or.inr ⟨(form_det _ _ h₃.left.right_den h₃.right.left_den).mp hx,
    (form_det _ _ h₃.left.left_den h₃.right.right_den).mp hy⟩)

end Present

end
end
end Collisions.Bilinear
