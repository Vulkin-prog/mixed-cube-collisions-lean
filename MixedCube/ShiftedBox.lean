module

public import MixedCube.ModelLower
public import PrimeResidues.RealCompletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Translation of the modular hyperbola estimate to an arbitrary rectangle -/

namespace Collisions.Bezout
open Finset Real Filter Residues.Hyperbola
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology

variable {q d i j m n r s k u v : ℕ} {a : (ZMod q)ˣ}
    {X Y Z A B C D E H K M N L U V Δ δ σ ε : ℝ} {S T : Finset ℤ}
    {b w x y : ℤ} {P : Finset (ℤ × ℤ)} {ι : Type*}

theorem tail_range (hi : i ≤ m) (F : ℕ → ℝ) :
    ∑ t ∈ Ioc i m, F t = (∑ t ∈ Icc 1 m, F t) - ∑ t ∈ Icc 1 i, F t := by
  rw [← sum_sdiff_eq_sub (Icc_subset_Icc_right hi)]
  exact sum_congr (by ext; simp; omega) fun _ _ => rfl

variable [NeZero q]

def rectangle (i m j n : ℕ) (a : (ZMod q)ˣ) :=
  ∑ t ∈ Ioc i m, ∑ v ∈ Ioc j n, indicator a t v

omit [NeZero q] in
theorem rectangle_eq (hi : i ≤ m) (hj : j ≤ n) (a : (ZMod q)ˣ) :
    rectangle i m j n a = (count m n a-count m j a) - (count i n a-count i j a) := by
  rw [rectangle,tail_range hi]
  simp_rw [tail_range hj,sum_sub_distrib,count]

theorem box_upper (hi : i ≤ m) (hj : j ≤ n) (hm : (m:ℝ) ≤ X) (hn : (n:ℝ) ≤ Y)
    (a : (ZMod q)ˣ) :
    rectangle i m j n a ≤ ((m:ℝ)-i)*(n-j)/q + 4*cost q X Y := by
  have hx := (Nat.cast_le.mpr hi).trans hm
  have hy := (Nat.cast_le.mpr hj).trans hn
  have hd : density q ≤ 1/(q:ℝ) := by
    have := NeZero.pos q
    rw [density]
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le q)) (by positivity :
      0 ≤ (q:ℝ)^2)).trans_eq (by field_simp)
  have he := mul_le_mul_of_nonneg_right hd (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi))
    (sub_nonneg.mpr (Nat.cast_le.mpr hj)))
  rw [rectangle_eq hi hj,mul_div_assoc,div_eq_mul_inv]
  rw [one_div] at he
  linarith only [he,(abs_le.mp (count_error a hm hn)).2,(abs_le.mp (count_error a hm hy)).1,
    (abs_le.mp (count_error a hx hn)).1,(abs_le.mp (count_error a hx hy)).2]

omit [NeZero q] in
theorem box_card {I : Finset (ℕ × ℕ)} (a : (ZMod q)ˣ)
    (h : ∀ z ∈ I, z.1 ∈ Ioc i m ∧ z.2 ∈ Ioc j n ∧
      (z.1:ZMod q)*(z.2:ZMod q) = a.val) : (I.card:ℝ) ≤ rectangle i m j n a := by
  rw [rectangle,← sum_product' (Ioc i m) (Ioc j n) (indicator a)]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg
    (show I ⊆ Ioc i m ×ˢ Ioc j n from fun z hz =>
      mem_product.mpr ⟨(h z hz).1,(h z hz).2.1⟩) (fun _ _ _ => indicator_nonneg ..))
  symm
  exact (sum_congr rfl fun z hz => show indicator a z.1 z.2 = 1 from
    by rw [indicator,ite_eq_left (h z hz).2.2]).trans (by simp)

end
end
end Collisions.Bezout
