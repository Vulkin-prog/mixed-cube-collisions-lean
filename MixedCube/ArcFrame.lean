module

public import MixedCube.ArcCodes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Placing the blocks on two translated intervals -/

namespace Collisions.Packing
open Finset Real Filter
open scoped Classical

@[expose] public section
noncomputable section

namespace Layout
variable (w : Layout) (o : ℤ)

/-- The origin o is on the left. The right blocks begin 3H later. -/
def connect (x y : ℕ) : ℤ × ℤ := (o+x,o+3*(w.H:ℤ)+y)
def f (r : ℤ) := w.front (r-o).toNat
def g (s : ℤ) := w.back (s-(o+3*(w.H:ℤ))).toNat
def sparse (p : Ticket) := w.connect o (w.x p) (w.y p)

/-- A complete square at the end of the last block provides density 1/16. -/
def square := range w.half ×ˢ range w.half
def thick (v : ℕ × ℕ) := w.connect o (w.stop+v.1) (w.stop+v.2)
def edges := (w.tickets.image (w.sparse o)) ∪ (w.square.image (w.thick o))

theorem unshift {x y x' y' : ℕ} (e : w.connect o x y = w.connect o x' y') :
    x = x' ∧ y = y' := by
  obtain ⟨hl,hr⟩ := Prod.mk.inj e
  exact ⟨by omega,by omega⟩

theorem inject : Set.InjOn (w.sparse o) ↑w.tickets := by
  intro p hp q hq he
  change p ∈ w.tickets at hp
  change q ∈ w.tickets at hq
  obtain ⟨hx,hy⟩ := w.unshift o he
  exact (decode hp).symm.trans ((congrArg₂ w.recover hx hy).trans (decode hq))

theorem square_inject : Function.Injective (w.thick o) := by
  intro p q he
  obtain ⟨hx,hy⟩ := w.unshift o he
  exact Prod.ext (Nat.add_left_cancel hx) (Nat.add_left_cancel hy)

theorem count_lower : w.half^2 ≤ (w.edges o).card := by
  have h : (w.square.image (w.thick o)).card ≤ (w.edges o).card :=
    card_le_card subset_union_right
  simpa only [card_image_of_injective _ (w.square_inject o),square,card_product,
    card_range,sq] using h

@[simp] theorem eval_f (x y : ℕ) : w.f o (w.connect o x y).1 = w.front x := by
  simp [connect,f]

@[simp] theorem eval_g (x y : ℕ) : w.g o (w.connect o x y).2 = w.back y := by
  simp [connect,g]

theorem eval_shift (x y : ℕ) :
    (((w.connect o x y).2:ℝ)-(w.connect o x y).1) = (y:ℝ)+3*w.H-x := by
  simp only [connect]
  push_cast
  ring

variable {w o} {p : Ticket} {v : ℕ × ℕ} {e : ℤ × ℤ}

theorem loc (he : e ∈ w.edges o) :
    o ≤ e.1 ∧ e.1 < o+w.width ∧ o+3*(w.H:ℤ) ≤ e.2 ∧ e.2 < o+3*(w.H:ℤ)+w.width ∧
      2*(w.H:ℤ) < e.2-e.1 ∧ e.2-e.1 ≤ 4*(w.H:ℤ) := by
  have hw := w.width_eq
  rcases mem_union.mp he with h|h
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hl,hr⟩ := within hp
    obtain ⟨hx,hy⟩ := before hp
    simp only [sparse,connect]
    unfold x at hx ⊢
    unfold y at hy ⊢
    omega
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    simp only [square,mem_product,mem_range] at hv
    have := w.twice
    simp only [thick,connect]
    omega

end Layout

end
end
end Collisions.Packing
