module

public import MixedCube.PairShift
public import MixedCube.RootClasses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The quadratic congruence for the two unit coordinates -/

namespace Collisions.Pairs
open Finset
open scoped Classical

@[expose] public section
noncomputable section

variable {x x' i θ : ℚ} {m m' h c : ℤ} {d D k k' P : ℕ}

variable {a b : (ZMod d)ˣ}

variable [NeZero d] {s t r v : ℤ} {z z' : (ZMod d)ˣ × (ZMod d)ˣ}


structure Valid (D : ℕ) (c v : ℤ) (θ : ℚ) (z : (ZMod d)ˣ × (ZMod d)ˣ) : Prop where
  shift : z.2.val = z.1.val + v
  top_eq : (top (d*D) θ:ZMod d) = (idx (d*D) θ:ZMod d)*c*((z.1⁻¹).val-(z.2⁻¹).val)

omit [NeZero d] in
theorem pair_codes (hD : 0 < D) (hx : Coord d D c (s-r) x k a)
    (hy : Coord d D c (t-r) x' k' b) :
    (D:ℤ) ∣ t-s ∧ Valid D c ((t-s)/D) (x-x') (a,b) := by
  obtain ⟨w,hw,ha⟩ := hx.code
  obtain ⟨w',hw',hb⟩ := hy.code
  have he : t-s = (D:ℤ)*(w'-w) := by rw [mul_sub,← hw',← hw]; ring
  refine ⟨⟨_,he⟩,?_,top_residue hx hy⟩
  dsimp only
  rw [he,Int.mul_ediv_cancel_left _ (by positivity),Int.cast_sub,hb,ha,add_sub_cancel]

omit [NeZero d] in
theorem Valid.quad (h : Valid D c v θ z) :
    (top (d*D) θ:ZMod d) * (z.1.val*(z.1.val+v)) =
      (idx (d*D) θ:ZMod d)*c*v := by
  rw [h.top_eq,← h.shift,mul_assoc]
  congr 1
  calc
    _ = z.2.val-z.1.val := by
      rw [sub_mul,← mul_assoc,Units.inv_mul,one_mul,mul_comm z.1.val,
        ← mul_assoc,Units.inv_mul,one_mul]
    _ = _ := by rw [h.shift,add_sub_cancel_left]

omit [NeZero d] in
theorem Valid.cancel (h : Valid D c v θ z) (h' : Valid D c v θ z')
    (hk : (idx (d*D) θ).Coprime d) (hc : c.natAbs.Coprime d) :
    (v:ZMod d) * (z.1.val*(z.1.val+v) - z'.1.val*(z'.1.val+v)) = 0 := by
  have hu := ((ZMod.isUnit_iff_coprime _ _).mpr hk).mul (int_unit hc)
  apply hu.mul_left_cancel
  rw [mul_zero,← mul_assoc, mul_sub,← h'.quad]
  conv_lhs => rhs; rw [h'.quad,← h.quad]
  ring

omit [NeZero d] in
theorem cancel_divisor (hd : 0 < d) {x : ℤ} (h : (d:ℤ) ∣ v*x) :
    ((d / v.natAbs.gcd d:ℕ):ℤ) ∣ x := by
  rw [Int.natCast_dvd,Int.natAbs_mul] at h
  have hh : d ∣ v.natAbs.gcd d*x.natAbs := by
    rw [← Nat.gcd_mul_right]
    exact Nat.dvd_gcd h (dvd_mul_right ..)
  apply Int.natCast_dvd.mpr
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_right v.natAbs hd)
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]

theorem Valid.root (h : Valid D c v θ z) (h' : Valid D c v θ z')
    (hk : (idx (d*D) θ).Coprime d) (hc : c.natAbs.Coprime d) :
    ((d / v.natAbs.gcd d:ℕ):ℤ) ∣
      1*rep z.1*(rep z.1-(-v))-rep z'.1*(rep z'.1+v) := by
  apply cancel_divisor (NeZero.pos d)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simpa only [one_mul,sub_neg_eq_add,rep_eq] using h.cancel h' hk hc

end
end
end Collisions.Pairs
