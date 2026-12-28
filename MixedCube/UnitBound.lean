module

public import MixedCube.UnitWave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The two uniform Weil majorants required by the pair count -/

namespace Collisions.Pairs
open Finset PrimeVariance
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate

variable {M N R T : ℝ} {S : Finset ℤ} {g : ℤ → ℝ} {p P d D k u l : ℕ} {c : ℤ}


variable [NeZero d]

theorem residue_divisor {g : ℕ} (hg : g ∣ d) (z : ℤ)
    (hz : g ∣ (z:ZMod d).val) : (g:ℤ) ∣ z := by
  have hh : ((z:ZMod d).val:ZMod g) = z := by
    simpa only [map_natCast,map_intCast] using
      congrArg (ZMod.castHom hg (ZMod g)) (ZMod.natCast_zmod_val (z:ZMod d))
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← hh,ZMod.natCast_eq_zero_iff]
  exact hz

theorem weil_factor {v w : ℕ} (hc : c.natAbs.Coprime d)
    (hw : l.gcd d ≤ w ∨ v.gcd d ≤ w) :
    (l.gcd (-c*(v:ℤ):ZMod d).val).gcd d ≤ w := by
  let n := (-c*(v:ℤ):ZMod d).val
  let a := (l.gcd n).gcd d
  have hd := NeZero.pos d
  have h1 : a ∣ d := Nat.gcd_dvd_right ..
  have h2 : a ∣ l.gcd n := Nat.gcd_dvd_left ..
  rcases hw with hw|hw
  · exact (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hd)
      (Nat.dvd_gcd (h2.trans (Nat.gcd_dvd_left ..)) h1)).trans hw
  · have hh : a ∣ ((-c*(v:ℤ)):ℤ).natAbs := Int.natCast_dvd.mp
      (residue_divisor h1 _ (by simpa [n] using (show a ∣ n from h2.trans (Nat.gcd_dvd_right ..))))
    rw [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast] at hh
    have ha := (hc.symm.of_dvd_left h1).dvd_of_dvd_mul_left hh
    exact (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hd) (Nat.dvd_gcd ha h1)).trans hw

theorem unitWave_bound {w : ℕ} (hd : 0 < D) (hc : c.natAbs.Coprime d)
    (ht : (d.divisors.card:ℝ) ≤ T) (hu : D ∣ u)
    (hw : l.gcd d ≤ w ∨ (u/D).gcd d ≤ w) :
    unitWave d D c l u ≤ T^2*d*w := by
  obtain ⟨v,rfl⟩ := hu
  rw [Nat.mul_div_cancel_left _ hd] at hw
  let n := (-c*(v:ℤ):ZMod d).val
  have h := Conjectures.SieveParity.KloostermanGeneralWeilBound d l n (NeZero.pos d)
  simp only [dite_eq_right (NeZero.ne d)] at h
  rw [unitWave_eq hd]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_assoc (T^2), mul_comm (d:ℝ)]
  have he : (((l.gcd n).gcd d):ℝ) ≤ w := Nat.cast_le.mpr (weil_factor hc hw)
  have hp := (Nat.cast_nonneg _).trans ht
  gcongr

end
end
end Collisions.Pairs
