module

public import MixedCube.GroupBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Packing centres with both the real and the congruence restrictions -/

namespace Collisions.Pairs
open Finset Graph
open scoped Classical

@[expose] public section
noncomputable section

namespace Sheet

variable {d : ℕ} (C : Sheet d) {r r' s t : ℤ} {θ φ : ℚ}

def centres (s t : ℤ) (z : Label d) := (C.paths s t).filter fun r => C.key s t r = z

variable [NeZero d]

variable {z : Label d}

omit [NeZero d] in
theorem key_angle (hz : z ∈ C.groups s t) : z.1 ∈ C.angles s t := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
  exact C.angle_mem hr

theorem centre_class (hr : r ∈ C.centres s t z) (hr' : r' ∈ C.centres s t z)
    (he : classKey (idx C.P z.1) s t r = classKey (idx C.P z.1) s t r') :
    ((idx C.P z.1*C.P:ℕ):ℤ) ∣ r-r' := by
  obtain ⟨h1,hk⟩ := mem_filter.mp hr
  obtain ⟨h2,hk'⟩ := mem_filter.mp hr'
  obtain ⟨hs,ht⟩ := C.mem_paths.mp h1
  obtain ⟨hs',_⟩ := C.mem_paths.mp h2
  have hh : z.1 = C.angle s t r := (congrArg Prod.fst hk).symm
  have hu : C.a (r,s) = C.a (r',s) := congrArg (fun z => z.2.1) (hk.trans hk'.symm)
  have hc := C.coord _ hs
  have hc' := C.coord _ hs'
  rw [Int.natCast_dvd]
  apply (C.coords_cop (C.key_angle (mem_image.mpr ⟨r,h1,hk⟩))).mul_dvd_of_dvd_of_dvd
  · have hd : idx C.P z.1 ∣ (s-r).natAbs.lcm (t-r).natAbs := by
      rw [hh];exact idx_dvd hc (C.coord _ ht)
    exact Int.natCast_dvd.mp (class_diff (idx_pos ..) (C.positive hs) (C.positive ht) hd he)
  · rw [hu] at hc
    exact Int.natCast_dvd.mp (Coord.stripe_diff hc hc')

theorem centres_count (hz : z ∈ C.groups s t) :
    ((C.centres s t z).card:ℝ) ≤
      C.T^2*(1+129*C.M/C.I s t/((idx C.P z.1:ℝ)*C.P)) := by
  let k := idx C.P z.1
  have hk : 0 < k := idx_pos ..
  have ha := C.tau_idx (C.key_angle hz)
  have hb : ((k.divisors ×ˢ k.divisors).card:ℝ) ≤ C.T^2 := by
    rw [card_product,Nat.cast_mul,← sq]
    exact pow_le_pow_left₀ (by positivity) ha _
  have hm := C.mp;have hp := C.prec;have hi := C.ip s t
  have hx := idx_pos C.P z.1
  refine (fibre_sum (classKey k s t) (fun _ _ => class_mem hk) ?_).trans
    (mul_le_mul_of_nonneg_right hb (by positivity))
  intro i hi
  refine packing (fun x : ℤ => (x:ℝ)) (by positivity) (by positivity) ?_ ?_
  · intro j hj l hl
    obtain ⟨h1,h2⟩ := mem_filter.mp (mem_filter.mp hj).1
    obtain ⟨h3,h4⟩ := mem_filter.mp (mem_filter.mp hl).1
    exact C.span h1 h3 (congrArg Prod.fst (h2.trans h4.symm))
  · intro j hj l hl hn
    rw [← Nat.cast_mul]
    exact Fibre.int_gap hn (C.centre_class (mem_filter.mp hj).1 (mem_filter.mp hl).1
      ((mem_filter.mp hj).2.trans (mem_filter.mp hl).2.symm))

end Sheet

end
end
end Collisions.Pairs
