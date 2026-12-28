module

public import MixedCube.CycleWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # A permutation exposing two unrepeated directions -/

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


def firstTwo (f : Fin 4 → Point) :=
  ∀ i j : Fin 4, i < 2 → i < j → det (f i) (f j) ≠ 0

theorem first_iff {f : Fin 4 → Point} : firstTwo f ↔
    det (f 0) (f 1) ≠ 0 ∧
    det (f 0) (f 2) ≠ 0 ∧
    det (f 0) (f 3) ≠ 0 ∧
    det (f 1) (f 2) ≠ 0 ∧
    det (f 1) (f 3) ≠ 0 := by
  constructor
  · intro h
    exact ⟨h 0 1 (by decide) (by decide),
      h 0 2 (by decide) (by decide),
      h 0 3 (by decide) (by decide),
      h 1 2 (by decide) (by decide),
      h 1 3 (by decide) (by decide)⟩
  rintro ⟨a,b,c,d,e⟩ i j hi hj
  fin_cases i <;> fin_cases j <;> first | exact False.elim (absurd hi (by decide)) | exact False.elim (absurd hj (by decide)) | exact a | exact b | exact c | exact d | exact e

theorem turn {A B : Point} (h : det A B ≠ 0) : det B A ≠ 0 := by
  rw [det_swap]
  exact neg_ne_zero.mpr h

theorem shared {A B C : Point} (ha : A ≠ 0) (hb : det B C ≠ 0)
    (he : det A B = 0) : det A C ≠ 0 :=
  fun hc => hb (parallel_chain ha he hc)

def orders (f g : Fin 4 → Fin 4) (h : ∀ i, g (f i) = i) (h' : ∀ i, f (g i) = i) :
    Equiv.Perm (Fin 4) := ⟨f,g,h,h'⟩

theorem reorder (f : Fin 4 → Point) (hn : ∀ i, f i ≠ 0)
    (ha : det (f 0) (f 1) ≠ 0) (hb : det (f 2) (f 3) ≠ 0)
    (hc : ¬(det (f 0) (f 2) = 0 ∧ det (f 1) (f 3) = 0))
    (hd : ¬(det (f 1) (f 2) = 0 ∧ det (f 0) (f 3) = 0)) :
    ∃ e : Equiv.Perm (Fin 4), firstTwo (f ∘ e) := by
  have hh (i j) (h : det (f i) (f j) = 0) : det (f j) (f i) = 0 := by
    rw [det_swap,h,neg_zero]
  by_cases h : det (f 0) (f 2) = 0
  · refine ⟨orders ![1,3,0,2] ![2,0,3,1] (by decide) (by decide),first_iff.mpr ?_⟩
    exact ⟨fun he => hc ⟨h,he⟩,turn ha,turn (shared (hn 2) ha (hh _ _ h)),turn (shared (hn 0) hb h),turn hb⟩
  by_cases h' : det (f 1) (f 3) = 0
  · refine ⟨orders ![0,2,1,3] ![0,2,1,3] (by decide) (by decide),first_iff.mpr ?_⟩
    exact ⟨h,ha,turn (shared (hn 3) (turn ha) (hh _ _ h')),turn (shared (hn 1) (turn hb) h'),hb⟩
  by_cases h₁ : det (f 1) (f 2) = 0
  · refine ⟨orders ![0,3,1,2] ![0,2,3,1] (by decide) (by decide),first_iff.mpr ?_⟩
    exact ⟨fun he => hd ⟨h₁,he⟩,ha,h,turn h',turn hb⟩
  by_cases h₂ : det (f 0) (f 3) = 0
  · refine ⟨orders ![1,2,0,3] ![2,0,1,3] (by decide) (by decide),first_iff.mpr ?_⟩
    exact ⟨h₁,turn ha,h',turn h,hb⟩
  exact ⟨Equiv.refl _,first_iff.mpr ⟨ha,h,h₂,h₁,h'⟩⟩

end
end
end Collisions.Bilinear
