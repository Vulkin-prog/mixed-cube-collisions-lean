module

public import MixedCube.SquareTwist
public import KloostermanComplements.ConstantMode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Recovering the integer under a rational form -/

namespace Collisions.Zero
open Finset Real Filter Complements Plane Columns Sampling.Cubes Peaks
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable [NeZero p] {F G : ZMod p → ℂ} {t : ℝ}


theorem rep_cast (z : ZMod p) : ((representative z:ℤ):ZMod p) = z := by
  unfold representative
  split <;> simp

theorem rep_size (z : ZMod p) : 2*|representative z| ≤ (p:ℤ) := by
  have hh := z.val_lt
  unfold representative
  rw [← abs_of_pos (by decide : (0:ℤ) < 2),← abs_mul,abs_le]
  split <;> omega

theorem rep_of_short (he : 2*|a| < (p:ℤ)) : representative (a:ZMod p) = a := by
  have hg := rep_size (a:ZMod p)
  apply sub_eq_zero.mp
  have hd : (p:ℤ) ∣ representative (a:ZMod p) - a :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (rep_cast (a:ZMod p)).symm
  rw [← abs_of_pos (by decide : (0:ℤ) < 2),← abs_mul,abs_le] at hg
  rw [← abs_of_pos (by decide : (0:ℤ) < 2),← abs_mul,abs_lt] at he
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)

variable [Fact p.Prime] {A : Form}

theorem form_rep (hd : (A.den:ZMod p) ≠ 0) (hx : A.whole x) (hc : A.centered p x) :
    (A.den:ℤ) * representative (dot (A.row p) (red p x)) = dot A.num x := by
  have he : dot (A.row p) (red p x) = (((dot A.num x)/(A.den:ℤ):ℤ):ZMod p) := by
    have H := A.read_mod hd (fun v => (v.val:ℂ)) hx hc
    rw [Form.read,ite_eq_left ⟨hx,hc⟩] at H
    exact ZMod.val_injective p (Nat.cast_injective (R := ℂ) H.symm)
  rw [he,rep_of_short,Int.mul_ediv_cancel' hx]
  have hp := Int.natCast_pos.mpr A.positive
  apply (mul_lt_mul_iff_left₀ hp).mp
  rw [mul_assoc,show |dot A.num x / (A.den:ℤ)| * (A.den:ℤ) = |dot A.num x| by
    conv_lhs => rhs; rw [← abs_of_pos hp]
    rw [← abs_mul,mul_comm,Int.mul_ediv_cancel' hx]]
  exact hc

theorem twist_form (hd : (A.den:ZMod p) ≠ 0) (hx : A.whole x) (hc : A.centered p x)
    (F : ZMod p → ℂ) (t : ℝ) :
    twisted (t*(A.den:ℝ)^2) F (dot (A.row p) (red p x)) =
      additive (t*((dot A.num x:ℤ):ℝ)^2)* F (dot (A.row p) (red p x)) := by
  rw [twisted,sqPhase,mul_assoc,← mul_pow,← Int.cast_natCast,← Int.cast_mul,form_rep hd hx hc]

end
end
end Collisions.Zero
