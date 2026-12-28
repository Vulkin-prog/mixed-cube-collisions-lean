module

public import MixedCube.ReducedProduct
public import MixedCube.UnitWave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The reduced denominator of the difference after multiplication by P -/

namespace Collisions.Pairs
open Finset
open scoped Classical

@[expose] public section
noncomputable section

variable {x x' i θ : ℚ} {m m' h c : ℤ} {d D k k' P : ℕ}

variable {a b : (ZMod d)ˣ}


def idx (P : ℕ) (θ : ℚ) := ((P:ℚ)*θ).den
def top (P : ℕ) (θ : ℚ) := ((P:ℚ)*θ).num

theorem idx_pos (P : ℕ) (θ : ℚ) : 0 < idx P θ := Rat.den_pos _

theorem top_eq (P : ℕ) (θ : ℚ) : (idx P θ:ℚ)*(P*θ) = top P θ := Rat.den_mul_eq_num _

theorem Coord.pos (h : Coord d D c m x k a) : 0 < k :=
  Nat.pos_of_dvd_of_pos (show k ∣ x.den by rw [h.den]; exact dvd_mul_left ..) x.den_pos

theorem Coord.clear (h : Coord d D c m x k a) {w : ℕ} (hw : k ∣ w) :
    ∃ n : ℤ, (w:ℚ)*((d*D:ℕ)*x) = n := by
  obtain ⟨y,rfl⟩ := hw
  refine ⟨y*x.num,?_⟩
  push_cast
  rw [← Rat.den_mul_eq_num,h.den]
  push_cast; ring

theorem idx_lcm (hx : Coord d D c m x k a) (hy : Coord d D c m' x' k' b) :
    idx (d*D) (x-x') ∣ k.lcm k' := by
  obtain ⟨n,hn⟩ := hx.clear (Nat.dvd_lcm_left k k')
  obtain ⟨v,hv⟩ := hy.clear (Nat.dvd_lcm_right k k')
  have hp := Nat.lcm_pos hx.pos hy.pos
  have he : ((d*D:ℕ):ℚ)*(x-x') = Rat.divInt (n-v) (k.lcm k') := by
    rw [Rat.divInt_eq_div,Int.cast_natCast,eq_div_iff (by positivity),Int.cast_sub,
      mul_comm _ (k.lcm k':ℚ),mul_sub,mul_sub,hn,hv]
  rw [idx,he]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd ..)

theorem idx_dvd (hx : Coord d D c m x k a) (hy : Coord d D c m' x' k' b) :
    idx (d*D) (x-x') ∣ m.natAbs.lcm m'.natAbs :=
  (idx_lcm hx hy).trans (Nat.lcm_dvd (hx.dvd.trans (Nat.dvd_lcm_left ..))
    (hy.dvd.trans (Nat.dvd_lcm_right ..)))

theorem idx_cop (hx : Coord d D c m x k a) (hy : Coord d D c m' x' k' b)
    (hs : Smooth d D) : (idx (d*D) (x-x')).Coprime (d*D) := by
  have hh := (hx.cop.mul_left hy.cop).of_dvd_left ((idx_lcm hx hy).trans (Nat.lcm_dvd_mul ..))
  exact Nat.coprime_mul_iff_right.mpr ⟨hh,hs.coprime hh⟩

theorem cross_num (hx : Coord d D c m x k a) (hy : Coord d D c m' x' k' b) :
    ((k:ℤ)*k')*(top (d*D) (x-x')) =
      (idx (d*D) (x-x'):ℤ)*(x.num*k'-x'.num*k) := by
  have hh : ((k:ℚ)*k')*(top (d*D) (x-x'):ℚ) =
      (idx (d*D) (x-x'):ℚ)*((x.num:ℚ)*k'-x'.num*k) := by
    rw [← top_eq,← Rat.den_mul_eq_num,← Rat.den_mul_eq_num,hx.den,hy.den]
    push_cast; ring
  exact_mod_cast hh

theorem top_residue (hx : Coord d D c m x k a) (hy : Coord d D c m' x' k' b) :
    (top (d*D) (x-x'):ZMod d) = (idx (d*D) (x-x'):ZMod d)*c*((a⁻¹).val-(b⁻¹).val) := by
  have he := ((ZMod.isUnit_iff_coprime _ _).mpr hx.cop).mul
    ((ZMod.isUnit_iff_coprime _ _).mpr hy.cop)
  apply he.mul_left_cancel
  have hf := congrArg (Int.cast (R := ZMod d)) (cross_num hx hy)
  push_cast at hf
  rw [hf,hx.num,hy.num]
  ring

end
end
end Collisions.Pairs
