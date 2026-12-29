module

public import MixedCube.ArcMissed
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Choosing the period while retaining both density margins -/

namespace Collisions.Packing
open Finset Real Filter
open scoped Classical

@[expose] public section
noncomputable section

variable {X ε u : ℝ} {w : Layout}

/-- The carrier period t² and the repetition count B can vary with X. -/
structure Scaled (w : Layout) (X u : ℝ) : Prop where
  start : 1 ≤ X
  lower : 16*X^u ≤ w.t
  rounded : (w.t:ℝ) < 16*X^u+1
  upper : (w.t:ℝ) ≤ 17*X^u
  long : X^(1/4:ℝ) ≤ w.B
  short : (w.B:ℝ) ≤ 2*X^(1/4:ℝ)

theorem realize (hx : 1 ≤ X) (hu : 0 < u) (n : ℕ) (hn : n ≤ 12) :
    ∃ w : Layout, w.n = n ∧ Scaled w X u := by
  have hp := zero_lt_one.trans_le hx
  let t := ⌈16*X^u⌉₊
  let b := ⌈X^(1/4:ℝ)⌉₊
  have ht : 0 < t := Nat.ceil_pos.mpr (by positivity)
  have hb : 0 < b := Nat.ceil_pos.mpr (by positivity)
  refine ⟨⟨t,b,n,ht,hb,hn⟩,rfl,hx,Nat.le_ceil _,Nat.ceil_lt_add_one (by positivity),?_,Nat.le_ceil _,?_⟩
  · have h := Real.one_le_rpow hx hu.le
    change (⌈16*X^u⌉₊:ℝ) ≤ _
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 16*X^u by positivity)]
  · have h := Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 1/4)
    change (⌈X^(1/4:ℝ)⌉₊:ℝ) ≤ _
    linarith [Nat.ceil_lt_add_one (show 0 ≤ X^(1/4:ℝ) by positivity)]

theorem density_at (s : Scaled w X u) (he : 17 ≤ X^(1/20-ε)) :
    X^ε * max (w.M^(-(1:ℝ)/4)) (X^(-(1:ℝ)/20)) ≤ 1/17 := by
  have hx := s.start
  have hp := zero_lt_one.trans_le hx
  have ht : (1:ℝ) ≤ w.t := by exact_mod_cast w.ht
  have hs : X^(1/4:ℝ) ≤ w.M := by
    rw [Layout.size]
    have h : (1:ℝ) ≤ 4*(w.t:ℝ)^2 := by nlinarith
    exact s.long.trans (le_mul_of_one_le_left (by positivity) h)
  have h : w.M^(-(1:ℝ)/4) ≤ X^(-(1:ℝ)/20) := by
    have hf := Real.rpow_le_rpow_of_nonpos (by positivity) hs
      (by norm_num : -(1:ℝ)/4 ≤ 0)
    rw [← Real.rpow_mul hp.le] at hf
    exact hf.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
  rw [max_eq_right h,← Real.rpow_add hp,show ε + -1/20 = -(1/20-ε) by ring]
  rw [Real.rpow_neg hp.le]
  exact inv_anti₀ (by norm_num) he |>.trans_eq (one_div _).symm

theorem size_at (s : Scaled w X u) (hu : u ≤ 1/20)
    (hx : 4000 < X^(3/20:ℝ)) : w.M*w.M ≤ X ∧ (w.denom:ℝ) < X := by
  have hp := zero_lt_one.trans_le s.start
  have small : (w.t:ℝ)^2 ≤ 289*X^(1/10:ℝ) := by
    have h := s.upper.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le s.start hu) (by norm_num))
    have ht := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow,← Real.rpow_mul_natCast hp.le] at ht
    convert ht using 1
    norm_num
  have hm : w.M ≤ 2312*X^(7/20:ℝ) := by
    rw [Layout.size]
    have h := mul_le_mul (mul_le_mul_of_nonneg_left small (by norm_num : (0:ℝ) ≤ 4))
      s.short (by positivity) (by positivity)
    rw [show (7:ℝ)/20 = 1/10+1/4 by norm_num,Real.rpow_add hp]
    exact h.trans_eq (by ring)
  have factor : 2312*X^(7/20:ℝ) ≤ X^(1/2:ℝ) := by
    calc
      _ ≤ X^(3/20:ℝ)*X^(7/20:ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by rw [← Real.rpow_add hp]; norm_num
  constructor
  · have h := hm.trans factor
    have ha := zero_le_one.trans w.unit
    refine (mul_le_mul h h ha (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hp]
    norm_num
  · unfold Layout.denom
    push_cast
    calc
      _ ≤ 13*(289*X^(1/10:ℝ)) := mul_le_mul_of_nonneg_left small (by norm_num)
      _ < X^(3/20:ℝ)*X^(1/10:ℝ) := by
        rw [← mul_assoc]
        exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ ≤ X := by
        rw [← Real.rpow_add hp]
        exact Real.rpow_le_self_of_one_le s.start (by norm_num)

end
end
end Collisions.Packing
