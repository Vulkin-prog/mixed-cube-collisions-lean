module

public import MixedCube.ShiftBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Reducing the edge and product fractions while retaining the real shift -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {M N R T b Δ : ℝ} {S : Finset ℤ}
  {E A : Finset Edge} {r s t l m a c : ℤ} {q d : ℕ} {e k : Edge} {f g : ℤ → ℝ}

def rounded (t : ℤ) (q : ℕ) (x : ℝ) : ℚ := Rat.divInt (tick t q x) (grid t q)

theorem rounded_cast (t : ℤ) (q : ℕ) (x : ℝ) :
    (rounded t q x:ℝ) = (tick t q x:ℝ)/grid t q := by
  rw [rounded,Rat.cast_divInt,Int.cast_natCast]

theorem rounded_dvd (t : ℤ) (q : ℕ) (x : ℝ) : (rounded t q x).den ∣ grid t q :=
  Int.natCast_dvd_natCast.mp (Rat.den_dvd ..)

def modOne (x y : ℚ) : Prop := ∃ i : ℤ, x-y=i

theorem rat_dvd {x u : ℚ} (h : modOne (m*x) u) : u.den ∣ x.den := by
  obtain ⟨z,hz⟩ := h
  have hp := x.den_pos
  have he : u = Rat.divInt (m*x.num-z*x.den) x.den := by
    rw [Rat.divInt_eq_div]
    push_cast
    rw [sub_div,mul_div_assoc,mul_div_assoc,Rat.num_div_den,div_self (by positivity)]
    linarith
  exact he.symm ▸ Int.natCast_dvd_natCast.mp (Rat.den_dvd (m*x.num-z*x.den) x.den)

theorem rat_gap {x u : ℚ} (h : |(x:ℝ)-u| * x.den*u.den < 1) : x = u := by
  have hp := x.den_pos
  have hu := u.den_pos
  have he : x.num*(u.den:ℤ)-u.num*x.den = 0 := by
    apply tiny_integer
    convert h using 1
    rw [← abs_of_pos (by positivity : 0 < (x.den:ℝ)),← abs_mul,
      ← abs_of_pos (by positivity : 0 < (u.den:ℝ)),← abs_mul]
    push_cast
    congr 1
    rw [Rat.cast_def,Rat.cast_def]
    field_simp
  simpa only [Rat.num_divInt_den] using
    (Rat.divInt_eq_divInt_iff (by positivity : (x.den:ℤ) ≠ 0)
      (by positivity : (u.den:ℤ) ≠ 0)).mpr (sub_eq_zero.mp he)

variable {y : ℤ → ℝ}
namespace Bundle
variable (h : Bundle M N R T b Δ t y S q a)
include h

theorem den (x : ℝ) : ((rounded t q x).den:ℝ) ≤ grid t q :=
  Nat.cast_le.mpr (Nat.le_of_dvd ((Nat.cast_pos (α := ℝ)).mp h.gp) (rounded_dvd ..))

theorem common_value (hi : m ∈ S) :
    modOne (m*rounded t q (y m)) (rounded t q b) := by
  obtain ⟨z,hz,_⟩ := h.product_lift hi
  have hp := (Nat.cast_pos (α := ℝ)).mp h.gp
  refine ⟨z,?_⟩
  rw [rounded,rounded,hz,Rat.divInt_eq_div,Rat.divInt_eq_div]
  push_cast
  field_simp
  ring

theorem residue_error (m : ℤ)
    (hs : N*(grid t q*|shift t q b|) ≤ T^8*R^6) :
    (rounded t q (y m)).den*(1+N*|shift t q b|) ≤ T^9*R^6 := by
  have ht := h.scale.tp
  have hr := h.scale.rp
  have hn := h.scale.np
  refine (mul_le_mul_of_nonneg_right (h.den _) (by positivity)).trans ?_
  have h1 := h.scale.mono (by norm_num : (2:ℝ) ≤ 10^24)
    (by decide : 6 < 9) (by decide : 5 ≤ 6)
  have h2 := h.scale.mono (by norm_num : (2:ℝ) ≤ 10^24)
    (by decide : 8 < 9) (by decide : 6 ≤ 6)
  linarith [h.grid_bound]

end Bundle

end
end
end Collisions.Graph
