module

public import MixedCube.ArcCodes
public import KloostermanComplements.CircleError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # How many sparse edges can a family of arcs cover? -/

namespace Collisions.Packing
open Finset Real Filter Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

namespace Layout
variable {w : Layout} {p q : Ticket} {X z : ℝ} {R : Finset ℝ}

/-- The product constraint holds with zero error on every selected edge. -/
theorem exact_edge (hp : p ∈ w.tickets) :
    Near (((w.y p:ℝ)+3*w.H-w.x p)*(w.back (w.y p)-w.front (w.x p))) 0 := by
  let k := ((p.1.2/w.t:ℕ):ℤ) - p.2.1
  refine ⟨(3*(w.t:ℤ)*(2*w.B) + w.t*p.2.2 + k)*k,?_⟩
  rw [sparse_gap,label_gap hp]
  apply le_of_eq
  apply abs_eq_zero.mpr
  simp only [k,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_ofNat,Int.cast_natCast]
  have := w.ht
  field_simp
  ring

theorem small_arc {m n d : ℕ} (hm : m < d) (hn : n < d) (hx : (d:ℝ) < X)
    (hu : Near ((m:ℝ)/d-z) (1/(2*X))) (hv : Near ((n:ℝ)/d-z) (1/(2*X))) :
    m = n := by
  have hd : (0:ℝ) < d := by exact_mod_cast (Nat.zero_le m).trans_lt hm
  have hp := hd.trans hx
  obtain ⟨k,hk⟩ := hu.sub hv
  rw [sub_sub_sub_cancel_right] at hk
  have ht : |(m:ℝ) - (d*k + n)| < 1 := by
    have h := mul_le_mul_of_nonneg_left hk hd.le
    rw [← abs_of_pos hd] at h
    have he : |(d:ℝ)| = (d:ℝ) := abs_of_pos hd
    rw [← abs_mul,he] at h
    refine lt_of_eq_of_lt (congrArg abs ?_) (h.trans_lt ?_)
    · field_simp
      ring
    · field_simp
      linarith
  have he : |(m:ℤ) - (d*k + n)| < 1 := by exact_mod_cast ht
  rw [abs_lt] at he
  have eq : (m:ℤ) = d*k + n := by omega
  have hu := congrArg (fun x : ℤ => x % (d:ℤ)) eq
  rw [Int.mul_add_emod_self_left,Int.emod_eq_of_lt (Int.natCast_nonneg m) (Int.ofNat_lt.mpr hm),
    Int.emod_eq_of_lt (Int.natCast_nonneg n) (Int.ofNat_lt.mpr hn)] at hu
  exact_mod_cast hu

/-- All labels meeting a given arc have the same code. -/
theorem separated (hx : (w.denom:ℝ) < X) (hp : p ∈ w.tickets) (hq : q ∈ w.tickets)
    (hu : Near (w.back (w.y p)-z) (1/(2*X))) (hv : Near (w.back (w.y q)-z) (1/(2*X))) :
    p.1 = q.1 := by
  rw [back_at hp] at hu
  rw [back_at hq] at hv
  exact number_inj hp hq (small_arc (number_lt hp) (number_lt hq) hx hu hv)

def hit (w : Layout) (X : ℝ) (R : Finset ℝ) (p : Ticket) :=
  ∃ z ∈ R, Near (w.back (w.y p)-z) (1/(2*X))

/-- Record one centre of a covering arc and the two repetition indices. -/
theorem hit_count (hx : (w.denom:ℝ) < X) (R : Finset ℝ) :
    (w.tickets.filter (w.hit X R)).card ≤ R.card * (4*w.t*w.B^2) := by
  let S := w.tickets.filter (w.hit X R)
  have pick : ∀ p ∈ S, ∃ z ∈ R, Near (w.back (w.y p)-z) (1/(2*X)) :=
    fun p h => (mem_filter.mp h).2
  choose! f hf h using pick
  have eq : (R ×ˢ w.repeats (2*w.B)).card = R.card * (4*w.t*w.B^2) := by
    simp only [repeats,card_product,card_range]
    ring
  rw [← eq]
  apply card_le_card_of_injOn (fun p : Ticket => (f p,p.2))
  · exact fun p hp => mem_product.mpr ⟨hf p hp,(split (mem_filter.mp hp).1).2.2.1⟩
  intro p hp q hq he
  obtain ⟨e,g⟩ := Prod.mk.inj he
  have hu := h p hp
  rw [e] at hu
  exact Prod.ext (separated hx (mem_filter.mp hp).1 (mem_filter.mp hq).1 hu (h q hq)) g

end Layout

end
end
end Collisions.Packing
