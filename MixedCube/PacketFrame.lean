module

public import MixedCube.Packets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # From pairs of patterns to primitive determinant frames -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column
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


namespace Packet

def Z₀ (θ : Packet) (x : Point) := (θ.c:ℤ) • x
def one (θ : Packet) (x X : Point) := readout θ.tags.1 θ.d (θ.Z₀ x) X
def two (θ : Packet) (x X : Point) := readout θ.tags.2 θ.d (θ.Z₀ x) X

def restoreFour (θ : Packet) (z : Point × Point) : Four :=
  (reassemble θ.tags.1 z.2 (θ.one z.1 z.2),reassemble θ.tags.2 z.2 (θ.two z.1 z.2))

structure Solution (w : Stage) (θ : Packet) (x X : Point) : Prop where
  prim : primitive x
  left : Determined w θ.tags.1 θ.d θ.signs.1 (θ.Z₀ x) X (θ.one x X)
  right : Determined w θ.tags.2 θ.d θ.signs.2 (θ.Z₀ x) X (θ.two x X)

end Packet

theorem Present.det_iff (h₃ : Present w G R θ) :
    det x X = θ.target w ↔ det X (θ.Z₀ x) = w.a*θ.d := by
  have := h₃.cp
  rw [← mul_right_inj' (show (θ.c:ℤ) ≠ 0 by positivity),h₃.D_mul,
    ← det_multiple,← Packet.Z₀,det_swap]
  simp

theorem Present.content_prim (h₃ : Present w G R θ) :
    primitive x ↔ Columns.content (θ.Z₀ x) = θ.c := by
  rw [Packet.Z₀,Columns.content_multiple,Columns.primitive_iff_content]
  exact ⟨fun h => by rw [h,mul_one],fun h => Nat.eq_of_mul_eq_mul_left h₃.cp
    (by simpa using h : θ.c*Columns.content x = θ.c*1)⟩

namespace Fixed
variable (h₄ : Fixed w G R θ z₆)
include h₄

theorem first_det : Determined w θ.tags.1 θ.d θ.signs.1 (Zcol w z₆.1) (Xcol z₆.1)
    (mark z₆.1 w) := by
  rw [← h₄.tag,← h₄.d,← h₄.s];exact h₄.left.determined

theorem second_det : Determined w θ.tags.2 θ.d θ.signs.2 (Zcol w z₆.1) (Xcol z₆.1)
    (mark z₆.2 w) := by
  rw [← h₄.tag',← h₄.d',← h₄.t,h₄.Z,h₄.X];exact h₄.right.determined

theorem present : Present w G R θ := ⟨_,fixed_iff.mpr h₄⟩

theorem has_frame :
    ∃ x, Packet.Solution w θ x (Xcol z₆.1) ∧ θ.restoreFour (x,Xcol z₆.1) = z₆ := by
  have he : θ.c ∣ Columns.content (Zcol w z₆.1) := dvd_of_eq h₄.c.symm
  obtain ⟨x,hx⟩ := Columns.divides_split he
  change θ.Z₀ x = Zcol w z₆.1 at hx
  have h₃ := h₄.present
  have ha : θ.one x (Xcol z₆.1) = mark z₆.1 w := by
    rw [Packet.one,hx];exact h₄.first_det.read.exact h₃.left
  have hb : θ.two x (Xcol z₆.1) = mark z₆.2 w := by
    rw [Packet.two,hx];exact h₄.second_det.read.exact h₃.right
  refine ⟨x,⟨h₃.content_prim.mpr (by rw [hx];exact h₄.c),?_,?_⟩,?_⟩
  · rw [ha,hx];exact h₄.first_det
  · rw [hb,hx];exact h₄.second_det
  simp only [Packet.restoreFour,ha,hb,← h₄.tag,← h₄.tag',h₄.left.inverse]
  exact Prod.ext rfl (by rw [h₄.X];exact h₄.right.inverse)

end Fixed

end
end
end Collisions.Bilinear
