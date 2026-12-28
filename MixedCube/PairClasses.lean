module

public import MixedCube.PairDenominator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Two gcds determine the residue class of the centre modulo k -/

namespace Collisions.Pairs
open Finset
open scoped Classical

@[expose] public section
noncomputable section

variable {x x' i θ : ℚ} {m m' h c : ℤ} {d D k k' P : ℕ}

variable {a b : (ZMod d)ˣ}


variable {s t r r' : ℤ}

theorem gcd_lcm {n u v : ℕ} (hn : 0 < n) (hu : 0 < u) (hv : 0 < v) (he : n ∣ u.lcm v) :
    (n.gcd u).lcm (n.gcd v) = n := by
  have ha := Nat.gcd_pos_of_pos_left u hn
  have hb := Nat.gcd_pos_of_pos_left v hn
  have hh : (n.gcd u).lcm (n.gcd v) = n.gcd (u.lcm v) := by
    refine Nat.eq_of_factorization_eq (Nat.lcm_pos ha hb).ne'
      (Nat.gcd_pos_of_pos_left _ hn).ne' fun p => ?_
    rw [Nat.factorization_lcm ha.ne' hb.ne',Nat.factorization_gcd hn.ne' hu.ne',
      Nat.factorization_gcd hn.ne' hv.ne',Nat.factorization_gcd hn.ne' (Nat.lcm_pos hu hv).ne',
      Nat.factorization_lcm hu.ne' hv.ne']
    simp only [Finsupp.inf_apply,Finsupp.sup_apply,inf_sup_left]
  exact hh.trans (Nat.gcd_eq_left he)

def classKey (k : ℕ) (s t r : ℤ) := (k.gcd (s-r).natAbs,k.gcd (t-r).natAbs)

theorem class_mem (hk : 0 < k) : classKey k s t r ∈ k.divisors ×ˢ k.divisors :=
  mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hk.ne'⟩,
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hk.ne'⟩⟩

theorem gcd_diff (he : k.gcd (s-r).natAbs = k.gcd (s-r').natAbs) :
    (k.gcd (s-r).natAbs:ℤ) ∣ r-r' := by
  have h1 : (k.gcd (s-r).natAbs:ℤ) ∣ s-r := Int.natCast_dvd.mpr (Nat.gcd_dvd_right ..)
  have h2 : (k.gcd (s-r).natAbs:ℤ) ∣ s-r' := by
    rw [he]; exact Int.natCast_dvd.mpr (Nat.gcd_dvd_right ..)
  simpa only [sub_sub_sub_cancel_left] using dvd_sub h2 h1

theorem class_diff (hk : 0 < k) (hm : 0 < s-r) (hm' : 0 < t-r)
    (hd : k ∣ (s-r).natAbs.lcm (t-r).natAbs) (he : classKey k s t r = classKey k s t r') :
    (k:ℤ) ∣ r-r' := by
  have hh := gcd_lcm hk (Int.natAbs_pos.mpr hm.ne') (Int.natAbs_pos.mpr hm'.ne') hd
  refine Int.natCast_dvd.mpr (hh ▸ ?_)
  exact Nat.lcm_dvd (Int.natCast_dvd.mp (gcd_diff (congrArg Prod.fst he)))
    (Int.natCast_dvd.mp (gcd_diff (congrArg Prod.snd he)))

theorem Coord.stripe [NeZero d] (h : Coord d D c m x k a) :
    ((d*D:ℕ):ℤ) ∣ m-(D:ℤ)*rep a := by
  obtain ⟨w,hw,ha⟩ := h.code
  rw [hw,← mul_sub,Nat.cast_mul,mul_comm (d:ℤ)]
  refine mul_dvd_mul_left _ ?_
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,rep_eq,ha,sub_self]

theorem Coord.stripe_diff [NeZero d] (h : Coord d D c (s-r) x k a)
    (h' : Coord d D c (s-r') x' k' a) : ((d*D:ℕ):ℤ) ∣ r-r' := by
  simpa only [sub_sub_sub_cancel_right,sub_sub_sub_cancel_left] using dvd_sub h'.stripe h.stripe

end
end
end Collisions.Pairs
