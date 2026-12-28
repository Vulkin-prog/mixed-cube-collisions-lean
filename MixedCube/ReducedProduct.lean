module

public import MixedCube.SmoothSplit
public import MixedCube.EdgeFraction
public import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Clearing a product fraction on an integer edge -/

namespace Collisions.Pairs
open Finset Graph
open scoped Classical

@[expose] public section
noncomputable section

variable {x x' i θ : ℚ} {m m' h c : ℤ} {d D k k' P : ℕ}


theorem int_unit (hc : c.natAbs.Coprime d) : IsUnit (c:ZMod d) := by
  rw [ZMod.isUnit_intCast_iff_isCoprime,Int.isCoprime_iff_gcd_eq_one,Int.gcd,Int.natAbs_natCast]
  exact hc.symm

theorem clear_edge {n : ℕ} (hm : modOne ((m:ℚ)*x) i) (hd : x.den = i.den*n) :
    ∃ b : ℤ, m = n*b ∧ (b:ZMod i.den)*x.num = i.num := by
  obtain ⟨z,hz⟩ := hm
  have hn := Nat.pos_of_dvd_of_pos (show n ∣ x.den by rw [hd];exact dvd_mul_left ..) x.den_pos
  have he : m*x.num = (n:ℤ)*(i.num+z*i.den) := by
    have hh : (m:ℚ)*x.num = n*((i.num:ℚ)+z*i.den) := by
      rw [← Rat.den_mul_eq_num,← Rat.den_mul_eq_num,hd,Nat.cast_mul]
      linear_combination ((i.den:ℚ)*n)*hz
    exact_mod_cast hh
  have hc := x.reduced.of_dvd_right (show n ∣ x.den by rw [hd];exact dvd_mul_left ..)
  have hy : (n:ℤ) ∣ m*x.num := ⟨_,he⟩
  rw [Int.natCast_dvd,Int.natAbs_mul] at hy
  obtain ⟨b,hb⟩ := Int.natCast_dvd.mpr (hc.symm.dvd_of_dvd_mul_right hy)
  refine ⟨b,hb,?_⟩
  rw [hb,mul_assoc] at he
  have hf := mul_left_cancel₀ (show (n:ℤ) ≠ 0 by positivity) he
  rw [← Int.cast_mul,hf,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,
    mul_zero,add_zero]

structure Coord (d D : ℕ) (c m : ℤ) (x : ℚ) (k : ℕ) (a : (ZMod d)ˣ) : Prop where
  den : x.den = d*D*k
  cop : k.Coprime d
  dvd : k ∣ m.natAbs
  code : ∃ w : ℤ, m = (D:ℤ)*w ∧ (w:ZMod d) = a.val
  num : (x.num:ZMod d) = (k:ZMod d)*c*(a⁻¹).val

theorem get_coord (hm : modOne ((m:ℚ)*x) i) :
    ∃ (D k : ℕ) (a : (ZMod i.den)ˣ), Smooth i.den D ∧
      Coord i.den D i.num m x k a := by
  obtain ⟨n,hn⟩ := rat_dvd hm
  have hp := Nat.pos_of_dvd_of_pos (show n ∣ x.den by rw [hn];exact dvd_mul_left ..) x.den_pos
  obtain ⟨b,hb,he⟩ := clear_edge hm hn
  obtain ⟨D,k,hk,hs,hc⟩ := smooth_split i.den hp
  have hu : IsUnit (b:ZMod i.den) :=
    isUnit_of_mul_isUnit_left (he.symm ▸ int_unit i.reduced : IsUnit ((b:ZMod i.den)*x.num))
  have ha := ((ZMod.isUnit_iff_coprime _ _).mpr hc).mul hu
  let a := ha.unit
  have ha' : a.val = (k:ZMod i.den)*b := rfl
  rw [hk,Nat.cast_mul,mul_assoc] at hb
  refine ⟨D,k,a,hs,hn.trans (by rw [hk,mul_assoc]),hc,?_,⟨k*b,hb,?_⟩,?_⟩
  · rw [← Int.natCast_dvd,hb]
    exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  · rw [Int.cast_mul,Int.cast_natCast,ha']
  · apply a.isUnit.mul_right_cancel
    rw [mul_assoc,Units.inv_mul, mul_one,ha',mul_left_comm,mul_comm (x.num:ZMod i.den),he]

end
end
end Collisions.Pairs
