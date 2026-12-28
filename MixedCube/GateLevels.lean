module

public import MixedCube.GateSets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # Strict and closed thresholds for integral linear functions -/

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


def ceilingGate (A B : Point) (H : ℝ) : Gate := ⟨A,B,⌊H⌋+1⟩
def floorGate (A B : Point) (H : ℝ) : Gate := ⟨-A,-B,-⌊H⌋⟩

theorem upper_iff :
    (ceilingGate A B H).levelAt x X < (ceilingGate A B H).level ↔
    ((dot A x+dot B X:ℤ):ℝ) ≤ H := by
  rw [← Int.le_floor];exact Int.lt_add_one_iff

theorem lower_iff :
    (floorGate A B H).levelAt x X < (floorGate A B H).level ↔
    H < ((dot A x+dot B X:ℤ):ℝ) := by
  rw [← Int.floor_lt]
  simp only [floorGate,Gate.levelAt]
  rw [show dot (-A) x + dot (-B) X = -(dot A x+dot B X) by simp [dot];ring,neg_lt_neg_iff]

theorem Normal.upper (h : Normal w A B) (hh : |H| ≤ w.Y^3) :
    Near w (ceilingGate A B H) := ⟨h,(small_level w hh).2⟩
theorem Normal.lower (h : Normal w A B) (hh : |H| ≤ w.Y^3) :
    Near w (floorGate A B H) := by
  refine ⟨h.neg,?_⟩
  simp only [floorGate,Int.cast_neg,abs_neg]
  exact (small_level w hh).1

theorem Normal.zero_lt (h : Normal w A B) {v : Point → Point → ℤ}
    (he : ∀ x X, S₀ x X → dot A x + dot B X = v x X) :
    Cuts w S₀ (fun x X => 0 < v x X) 1 := by
  refine Cuts.atom (h.lower (H := 0) (by have := w.yp;rw [abs_zero];positivity)) ?_
  intro x X hx
  rw [lower_iff,he _ _ hx,Int.cast_pos]

theorem Normal.le_zero (h : Normal w A B) {v : Point → Point → ℤ}
    (he : ∀ x X, S₀ x X → dot A x + dot B X = v x X) :
    Cuts w S₀ (fun x X => v x X ≤ 0) 1 := by
  refine Cuts.atom (h.upper (H := 0) (by have := w.yp;rw [abs_zero];positivity)) ?_
  intro x X hx
  rw [upper_iff,he _ _ hx,Int.cast_nonpos]

theorem Normal.dyadic (h : Normal w A B) {v : Point → Point → ℤ}
    (hp : 0 < H) (hd : 0 < d) (hu : 2*H*d ≤ w.Y^3)
    (he : ∀ x X, S₀ x X → dot A x + dot B X = v x X*d) :
    Cuts w S₀ (fun x X => v x X ∈ dyad H) 2 := by
  have hh : |H*d| ≤ w.Y^3 := by rw [abs_of_pos (by positivity)];linarith [w.yp,pow_pos w.yp 3]
  have hh' : |2*H*d| ≤ w.Y^3 := by rw [abs_of_pos (by positivity)];exact hu
  have ha := h.lower hh
  have hb := h.upper hh'
  refine ⟨{floorGate A B (H*d),ceilingGate A B (2*H*d)},⟨card_le_two,?_⟩,?_⟩
  · intro b h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> assumption
  intro x X hx
  simp only [accepts,mem_insert,mem_singleton,or_imp,forall_and,forall_eq,
    lower_iff,upper_iff,he _ _ hx,Int.cast_mul,mem_dyad]
  rw [mul_lt_mul_iff_left₀ (Int.cast_pos.mpr hd),mul_le_mul_iff_left₀ (Int.cast_pos.mpr hd)]

end
end
end Collisions.Bilinear
