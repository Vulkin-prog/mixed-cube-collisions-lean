module

public import MixedCube.ArcWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A common integer grid for both sides of the examples -/

namespace Collisions.Packing
open Finset Real Filter
open scoped Classical

@[expose] public section
noncomputable section

namespace Layout
variable {w : Layout} {X : ℝ} {a : Code}

theorem on_grid (w : Layout) (a : Code) (d : ℕ) :
    ∃ k : ℤ, ((d*w.denom:ℕ):ℝ)*w.value a = k := by
  refine ⟨(d:ℤ)*number a,?_⟩
  have := w.denom_pos
  unfold value
  push_cast
  field_simp

/-- Enlarge the denominator to an integer p in [X, 2X]. -/
theorem shared_grid (hx : (w.denom:ℝ) < X) (o : ℤ) :
    ∃ p : ℕ, X ≤ p ∧ (p:ℝ) ≤ 2*X ∧ ∀ z : ℤ,
      (∃ i : ℤ, (p:ℝ)*w.f o z = i) ∧ (∃ j : ℤ, (p:ℝ)*w.g o z = j) := by
  have hd : (0:ℝ) < w.denom := by exact_mod_cast w.denom_pos
  have hp := hd.trans hx
  let d := ⌈X/(w.denom:ℝ)⌉₊
  refine ⟨d*w.denom,?_,?_,?_⟩
  · rw [Nat.cast_mul]
    exact (div_le_iff₀ hd).mp (Nat.le_ceil _)
  · rw [Nat.cast_mul]
    have h : (d:ℝ) < X/w.denom + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 := mul_lt_mul_of_pos_right h hd
    rw [add_mul,div_mul_cancel₀ _ hd.ne'] at h1
    linarith
  intro z
  constructor
  · unfold f front
    split
    · exact on_grid w _ d
    · exact ⟨0,by simp⟩
  · unfold g back
    split
    · exact on_grid w _ d
    · exact ⟨0,by simp⟩

end Layout

end
end
end Collisions.Packing
