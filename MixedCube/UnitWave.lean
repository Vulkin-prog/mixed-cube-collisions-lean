module

public import MixedCube.PhaseTest
public import Conjectures.SieveParity.KloostermanGeneralWeilBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Kloosterman sums on the unit group, including modulus one -/

namespace Collisions.Pairs
open Finset PrimeVariance
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate

variable {M N R T : ℝ} {S : Finset ℤ} {g : ℤ → ℝ} {p P d D k u l : ℕ} {c : ℤ}


variable [NeZero d]

def rep (a : (ZMod d)ˣ) : ℤ := (a.val.val:ℤ)

@[simp] theorem rep_eq (a : (ZMod d)ˣ) : (rep a : ZMod d) = a.val := by
  simp [rep]

def unitWave (d : ℕ) [NeZero d] (D : ℕ) (c : ℤ) (l u : ℕ) :=
  wave (univ : Finset (ZMod d)ˣ) fun a =>
    (u:ℝ)*(-(c:ℝ)*rep a⁻¹/((d:ℝ)*D)) + l*((D:ℝ)*rep a)/((d:ℝ)*D)

theorem reduce_numerator (z : ℤ) (x : ℕ) :
    phase ((z:ℝ)*x/d) = phase (((z:ZMod d).val:ℝ)*x/d) := by
  have he (v : ℤ) : phase ((v:ℝ)*x/d) = ZMod.stdAddChar ((v:ZMod d)*(x:ZMod d)) := by
    rw [← Int.cast_natCast (R := ZMod d) x,← Int.cast_mul,phase_std,Int.cast_mul,Int.cast_natCast]
  rw [he,← Int.cast_natCast (R := ℝ) (z : ZMod d).val,he,Int.cast_natCast,ZMod.natCast_zmod_val]

theorem unitWave_eq (hd : 0 < D) (c : ℤ) (l v : ℕ) :
    let n := (-c*(v:ℤ):ZMod d).val
    unitWave d D c l (D*v) =
      ‖∑ x : (ZMod d)ˣ, Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*
        (((l*x.val.val + n*(x⁻¹).val.val:ℕ):ℂ)/(d:ℂ)))‖^2 := by
  intro n
  unfold unitWave wave
  congr 2
  refine sum_congr rfl fun a _ => ?_
  have hd' := NeZero.pos d
  let z : ℤ := -c*v
  have hz : (z:ZMod d).val = n := by simp [z,n]
  have he : ((D*v:ℕ):ℝ)*(-(c:ℝ)*rep a⁻¹/((d:ℝ)*D)) + l*((D:ℝ)*rep a)/((d:ℝ)*D) =
      (l:ℝ)*a.val.val/d + (z:ℝ)*(a⁻¹).val.val/d := by
    unfold rep z
    push_cast; field_simp; ring
  dsimp only
  rw [he,phase_add,reduce_numerator z,hz,← phase_add,phase]
  push_cast; ring_nf

end
end
end Collisions.Pairs
