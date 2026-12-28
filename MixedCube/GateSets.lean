module

public import MixedCube.PacketQuad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # Composition of bounded integral half-spaces -/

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


def Normal (w : Stage) (A B : Point) :=
  (A ≠ 0 ∨ B ≠ 0) ∧ size A ≤ w.L^6 ∧ size B ≤ w.L^4

def Near (w : Stage) (g : Gate) :=
  Normal w g.left g.right ∧ |(g.level:ℝ)| ≤ w.Y^4

def accepts (Γ : Finset Gate) (x X : Point) := ∀ b ∈ Γ, b.levelAt x X < b.level

structure Limited (w : Stage) (Γ : Finset Gate) (k : ℕ) : Prop where
  card : Γ.card ≤ k
  good : ∀ b ∈ Γ, Near w b

theorem Limited.join (ha : Limited w Γ₁ b₅) (hb : Limited w Γ₂ b₆) :
    Limited w (Γ₁ ∪ Γ₂) (b₅+b₆) := by
  refine ⟨(card_union_le _ _).trans (Nat.add_le_add ha.card hb.card),?_⟩
  intro b h
  exact (mem_union.mp h).elim (ha.good b) (hb.good b)

theorem accepts_join : accepts (Γ₁ ∪ Γ₂) x X ↔ accepts Γ₁ x X ∧ accepts Γ₂ x X := by
  simp only [accepts,mem_union,or_imp,forall_and]

def Cuts (w : Stage) (H P : Point → Point → Prop) (n : ℕ) :=
  ∃ Γ, Limited w Γ n ∧ ∀ x X, H x X → (accepts Γ x X ↔ P x X)

theorem Cuts.both (hh : Cuts w S₀ P₁ b₅) (hk : Cuts w S₀ P₂ b₆) :
    Cuts w S₀ (fun x X => P₁ x X ∧ P₂ x X) (b₅+b₆) := by
  obtain ⟨Γ,hΓ,h⟩ := hh
  obtain ⟨Γ',hΓ',h'⟩ := hk
  refine ⟨_,hΓ.join hΓ',fun x X hx => ?_⟩
  rw [accepts_join,h _ _ hx,h' _ _ hx]

theorem Cuts.congr (hh : Cuts w S₀ P₁ b₅) (he : ∀ x X, S₀ x X → (P₁ x X ↔ P₂ x X)) :
    Cuts w S₀ P₂ b₅ := by
  obtain ⟨Γ,hΓ,h⟩ := hh
  exact ⟨_,hΓ,fun x X hx => (h _ _ hx).trans (he _ _ hx)⟩

theorem Cuts.restrict (hh : Cuts w S₀ P₁ b₅) (he : ∀ x X, T₀ x X → S₀ x X) :
    Cuts w T₀ P₁ b₅ := by
  obtain ⟨Γ,hΓ,h⟩ := hh
  exact ⟨_,hΓ,fun x X hx => h _ _ (he _ _ hx)⟩

theorem Cuts.atom (ha : Near w gate₀) (he : ∀ x X, S₀ x X →
    (gate₀.levelAt x X < gate₀.level ↔ P₁ x X)) : Cuts w S₀ P₁ 1 := by
  refine ⟨{gate₀},⟨by simp,by simpa using ha⟩,?_⟩
  intro x X hx
  simpa only [accepts,mem_singleton,forall_eq] using he x X hx

theorem Normal.neg (ha : Normal w A B) : Normal w (-A) (-B) := by
  simpa [Normal,size] using ha

theorem Normal.scale {k : ℤ} (ha : Normal w A B) (hk : |k| = 1) :
    Normal w (k • A) (k • B) := by
  rcases abs_eq (by norm_num : (0:ℤ) ≤ 1) |>.mp hk with rfl|rfl
  · simpa using ha
  simpa using ha.neg

theorem small_level (w : Stage) (hh : |H| ≤ w.Y^3) :
    |(⌊H⌋:ℝ)| ≤ w.Y^4 ∧ |((⌊H⌋+1:ℤ):ℝ)| ≤ w.Y^4 := by
  have hh' : w.Y^3+1 ≤ w.Y^4 := by
    nlinarith [w.reserve.ytwo,one_le_pow₀ (n := 3) w.yone,
      mul_le_mul_of_nonneg_right w.reserve.ytwo (by have := w.yp;positivity : 0 ≤ w.Y^3)]
  rw [abs_le] at hh
  push_cast
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith [Int.floor_le H,Int.lt_floor_add_one H]

end
end
end Collisions.Bilinear
