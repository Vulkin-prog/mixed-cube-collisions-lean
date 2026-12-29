module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Twelve complete blocks and a split block for the arc problem -/

namespace Collisions.Packing
open Finset Real Filter
open scoped Classical

@[expose] public section
noncomputable section

/-- The block length H is twice a multiple of t². There are n full
blocks. The first half of the last block is used for sparse edges and
the second half gives a positive density independently of t. -/
structure Layout where
  t : ℕ
  B : ℕ
  n : ℕ
  ht : 0 < t
  hB : 0 < B
  hn : n ≤ 12

abbrev Code := ℕ × ℕ
abbrev Ticket := Code × (ℕ × ℕ)

namespace Layout
variable (w : Layout)

def half := w.t^2*w.B
def H := w.t^2*(2*w.B)
def stop := w.H*w.n + w.half
def width := w.H*(w.n+1)

theorem half_pos : 0 < w.half := by
  have := w.ht
  have := w.hB
  unfold half
  positivity

theorem twice : w.H = 2*w.half := by
  unfold H half
  ring

theorem pos : 0 < w.H := by rw [w.twice]; exact Nat.mul_pos (by decide) w.half_pos

theorem width_eq : w.width = w.stop + w.half := by
  unfold width stop
  rw [Nat.mul_add,Nat.mul_one]
  rw [w.twice]
  omega

/-- Within block b, right offset a+t²j and left offset a mod t + ti.
The two offsets agree modulo t. A code is the pair (b,a). -/
def tags (I : Finset ℕ) := I ×ˢ range (w.t^2)
def repeats (D : ℕ) := range (w.t*D) ×ˢ range D
def tickets := (w.tags (range w.n) ×ˢ w.repeats (2*w.B)) ∪
  (w.tags {w.n} ×ˢ w.repeats w.B)

theorem ticket_count : w.tickets.card = (4*w.n+1)*w.t^3*w.B^2 := by
  have h : Disjoint (w.tags (range w.n) ×ˢ w.repeats (2*w.B))
      (w.tags {w.n} ×ˢ w.repeats w.B) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    have hl := mem_range.mp (mem_product.mp (mem_product.mp hp).1).1
    have hr := mem_singleton.mp (mem_product.mp (mem_product.mp hq).1).1
    exact (ne_of_lt hl) hr
  rw [tickets,card_union_of_disjoint h]
  simp only [tags,repeats,card_product,card_range,card_singleton]
  ring

def left (p : Ticket) := w.t*p.2.1 + p.1.2%w.t
def right (p : Ticket) := w.t^2*p.2.2 + p.1.2
def x (p : Ticket) := w.H*p.1.1 + w.left p
def y (p : Ticket) := w.H*p.1.1 + w.right p

variable {w} {p q : Ticket}

theorem split (hp : p ∈ w.tickets) :
    p.1.1 ≤ w.n ∧ p.1.2 < w.t^2 ∧ p.2 ∈ w.repeats (2*w.B) ∧
    (p.1.1 = w.n → p.2 ∈ w.repeats w.B) := by
  simp only [tickets,tags,repeats,mem_union,mem_product,mem_singleton,mem_range] at hp ⊢
  rcases hp with ⟨⟨h,a⟩,i,j⟩ | ⟨⟨h,a⟩,i,j⟩
  · exact ⟨h.le,a,⟨i,j⟩,fun e => False.elim ((ne_of_lt h) e)⟩
  · have := Nat.mul_le_mul_left w.t (show w.B ≤ 2*w.B by omega)
    exact ⟨h.le,a,⟨by omega,by omega⟩,fun _ => ⟨i,j⟩⟩

theorem place {d k l r : ℕ} (hr : r < d) (hk : k < l) : d*k+r < d*l :=
  calc
    _ < d*k+d := Nat.add_lt_add_left hr _
    _ = d*(k+1) := by rw [Nat.mul_succ]
    _ ≤ _ := Nat.mul_le_mul_left _ hk

theorem offsets {D : ℕ} (ha : p.1.2 < w.t^2) (hp : p.2 ∈ w.repeats D) :
    w.left p < w.t^2*D ∧ w.right p < w.t^2*D := by
  obtain ⟨hi,hj⟩ := mem_product.mp hp
  refine ⟨?_,place ha (mem_range.mp hj)⟩
  rw [sq,Nat.mul_assoc]
  exact place (Nat.mod_lt _ w.ht) (mem_range.mp hi)

theorem within (hp : p ∈ w.tickets) : w.left p < w.H ∧ w.right p < w.H :=
  offsets (split hp).2.1 (split hp).2.2.1

theorem before (hp : p ∈ w.tickets) : w.x p < w.stop ∧ w.y p < w.stop := by
  obtain ⟨hb,ha,_,last⟩ := split hp
  rcases hb.eq_or_lt with he|hl
  · obtain ⟨h1,h2⟩ := offsets ha (last he)
    unfold x y stop
    rw [he]
    exact ⟨Nat.add_lt_add_left h1 _,Nat.add_lt_add_left h2 _⟩
  · obtain ⟨h1,h2⟩ := within hp
    exact ⟨lt_of_lt_of_le (place h1 hl) (Nat.le_add_right _ _),
      lt_of_lt_of_le (place h2 hl) (Nat.le_add_right _ _)⟩

end Layout

end
end
end Collisions.Packing
