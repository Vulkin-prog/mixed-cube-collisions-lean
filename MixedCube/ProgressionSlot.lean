module

public import MixedCube.ShiftedBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # An increasing lift after division by the step of a progression -/

namespace Collisions.Bezout
open Finset Real Filter Residues.Hyperbola
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology

variable {q d i j m n r s k u v : ℕ} {a : (ZMod q)ˣ}
    {X Y Z A B C D E H K M N L U V Δ δ σ ε : ℝ} {S T : Finset ℤ}
    {b w x y : ℤ} {P : Finset (ℤ × ℤ)} {ι : Type*}

def Progression (d : ℕ) (H : ℝ) (S : Finset ℤ) :=
  ∀ x ∈ S, ∀ y ∈ S, (d:ℤ) ∣ x-y ∧ (x:ℝ)-y ≤ H

def loc (i d : ℕ) (b x : ℤ) := i + 1 + ((x-b)/(d:ℤ)).toNat

theorem loc_eq (i : ℕ) (hd : 0 < d) (hb : b ≤ x) (h : (d:ℤ) ∣ x-b) :
    ((loc i d b x:ℤ)-i-1)*d = x-b := by
  rw [loc,Nat.cast_add,Int.toNat_of_nonneg (Int.ediv_nonneg (sub_nonneg.mpr hb)
    (by positivity)),Nat.cast_add,Nat.cast_one]
  convert Int.ediv_mul_cancel h using 2
  omega

theorem loc_range (i : ℕ) (hd : 0 < d) (hb : b ≤ x) (h : (d:ℤ) ∣ x-b)
    (hh : (x:ℝ)-b ≤ H) : loc i d b x ∈ Ioc i (i+1+⌊H/d⌋₊) := by
  have he := loc_eq i hd hb h
  have hf : loc i d b x - (i+1) ≤ ⌊H/d⌋₊ := by
    refine Nat.le_floor ((le_div_iff₀ (by positivity : 0 < (d:ℝ))).mpr ?_)
    have hl : i+1 ≤ loc i d b x := by unfold loc;omega
    rw [Nat.cast_sub hl,Nat.cast_add,Nat.cast_one,← sub_sub]
    exact (by exact_mod_cast he : ((loc i d b x:ℝ)-i-1)*d = x-b).trans_le hh
  exact mem_Ioc.mpr ⟨by unfold loc;omega,by omega⟩

variable [NeZero q]

def originAt (q : ℕ) [NeZero q] (b : ℤ) (u : (ZMod q)ˣ) :=
  ((b:ZMod q)*(u⁻¹).val - 1).val

theorem loc_cast (hd : 0 < d) (hc : d.Coprime q) (hb : b ≤ x)
    (h : (d:ℤ) ∣ x-b) :
    (loc (originAt q b (ZMod.unitOfCoprime d hc)) d b x:ZMod q) =
      (x:ZMod q)*((ZMod.unitOfCoprime d hc)⁻¹).val := by
  let u := ZMod.unitOfCoprime d hc
  let i := originAt q b u
  have he : ((loc i d b x:ZMod q)-i-1)*d = x-b := by
    exact_mod_cast congrArg (fun z : ℤ => (z:ZMod q)) (loc_eq i hd hb h)
  have hi : (i:ZMod q) = b*(u⁻¹).val-1 := ZMod.natCast_zmod_val _
  have hw : (d:ZMod q)*(u⁻¹).val = 1 := Units.mul_inv u
  change (loc i d b x:ZMod q) = (x:ZMod q)*(u⁻¹).val
  have hs := congrArg (· * (u⁻¹).val) he
  rw [mul_assoc,hw,mul_one,hi] at hs
  linear_combination hs

end
end
end Collisions.Bezout
