module

public import MixedCube.ArcBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Decoding the occupied positions and their circle labels -/

namespace Collisions.Packing
open Finset Real Filter
open scoped Classical

@[expose] public section
noncomputable section

namespace Layout
variable (w : Layout)

def denom := 13*w.t^2
def number (a : Code) := 13*a.2+a.1
def value (a : Code) : ℝ := (number a:ℝ)/w.denom
def front (x : ℕ) : ℝ :=
  if x < w.stop then w.value (x/w.H,x%w.H) else 0
def back (y : ℕ) : ℝ :=
  if y < w.stop then w.value (y/w.H,(y%w.H)%(w.t^2)) else 0

def recover (x y : ℕ) : Ticket :=
  ((y/w.H,(y%w.H)%(w.t^2)),(x%w.H/w.t,y%w.H/(w.t^2)))

theorem denom_pos : 0 < w.denom := by
  have := w.ht
  unfold denom
  positivity

variable {w} {p q : Ticket}

theorem left_at (hp : p ∈ w.tickets) :
    w.x p / w.H = p.1.1 ∧ w.x p % w.H = w.left p := by
  have h := (within hp).1
  unfold x
  rw [Nat.mul_add_div w.pos,Nat.div_eq_of_lt h,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt h]
  exact ⟨rfl,rfl⟩

theorem right_at (hp : p ∈ w.tickets) :
    w.y p / w.H = p.1.1 ∧ w.y p % w.H = w.right p := by
  have h := (within hp).2
  unfold y
  rw [Nat.mul_add_div w.pos,Nat.div_eq_of_lt h,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt h]
  exact ⟨rfl,rfl⟩

theorem letter (hp : p ∈ w.tickets) : w.right p % w.t^2 = p.1.2 := by
  rw [right,Nat.mul_add_mod,Nat.mod_eq_of_lt (split hp).2.1]

theorem decode (hp : p ∈ w.tickets) : w.recover (w.x p) (w.y p) = p := by
  rw [recover,(right_at hp).1,(right_at hp).2,letter hp,(left_at hp).2,left,
    Nat.mul_add_div w.ht,Nat.div_eq_of_lt (Nat.mod_lt _ w.ht),Nat.add_zero,
    right,Nat.mul_add_div (pow_pos w.ht _),Nat.div_eq_of_lt (split hp).2.1,Nat.add_zero]

theorem front_at (hp : p ∈ w.tickets) :
    w.front (w.x p) = w.value (p.1.1,w.left p) := by
  rw [front,ite_eq_left (before hp).1,(left_at hp).1,(left_at hp).2]

theorem back_at (hp : p ∈ w.tickets) :
    w.back (w.y p) = w.value p.1 := by
  rw [back,ite_eq_left (before hp).2,(right_at hp).1,(right_at hp).2,letter hp]

theorem block_lt (hp : p ∈ w.tickets) : p.1.1 < 13 :=
  Nat.lt_succ_of_le ((split hp).1.trans w.hn)

theorem number_lt (hp : p ∈ w.tickets) : number p.1 < w.denom :=
  place (block_lt hp) (split hp).2.1

theorem number_inj (hp : p ∈ w.tickets) (hq : q ∈ w.tickets)
    (e : number p.1 = number q.1) : p.1 = q.1 := by
  unfold number at e
  have := block_lt hp
  have := block_lt hq
  exact Prod.ext (by omega) (by omega)

theorem sparse_gap (w : Layout) (p : Ticket) :
    (w.y p:ℝ)+3*w.H-w.x p =
    w.t * (3*(w.t:ℝ)*(2*w.B) + w.t*p.2.2 + ((p.1.2/w.t:ℕ):ℝ) - p.2.1) := by
  have e : (p.1.2:ℝ) = ((p.1.2%w.t:ℕ):ℝ) + (w.t:ℝ)*((p.1.2/w.t:ℕ):ℝ) := by
    exact_mod_cast (Nat.mod_add_div _ _).symm
  unfold x y H left right
  push_cast
  rw [e]
  ring

theorem label_gap (hp : p ∈ w.tickets) :
    w.back (w.y p) - w.front (w.x p) =
      (((p.1.2/w.t:ℕ):ℝ) - p.2.1)/w.t := by
  have ht := w.ht
  have e : (p.1.2:ℝ) = ((p.1.2%w.t:ℕ):ℝ) + (w.t:ℝ)*((p.1.2/w.t:ℕ):ℝ) := by
    exact_mod_cast (Nat.mod_add_div _ _).symm
  rw [front_at hp,back_at hp]
  simp only [value,number,denom,left]
  push_cast
  rw [e]
  field_simp
  ring

end Layout

end
end
end Collisions.Packing
