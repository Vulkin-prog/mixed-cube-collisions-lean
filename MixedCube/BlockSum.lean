module

public import MixedCube.TestLines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A sharp interval and its complete mean -/

namespace Collisions.Marked
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto ray ch l2)
open FreeNumerator.Conduct (pool mem_pool zeta chiDelta lifted)
open DirichletCharacter
open Complements.Central (tau Point Cover same target target_coe target_unit inside in_box below_power)
open Collisions.Progressions (Ambient Between Near Inner Small)
variable {ι κ μ : Type*} {p q c d j k l r i w z f m n h g b u v t e L₀ D₀ q₁ q₂ r₁ r₂ n₁ n₂ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ ν ω σ x y ζ t₁ t₂ : ℝ} {a s s' : ℤ}
    {F G : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {E : Finset ι} {f₁ f₂ : ι → ℂ}


open Collisions.Progressions (rawTest Test test test_apply onSet onSet_apply span count_class)
open Collisions.Progressions (weighted weighted_apply)
open Complements.Central (divisor_totient tau_one)
variable {P P' : Test}

def block (t k : ℕ) := test (range k) (fun n => t+n) 1

theorem block_apply (F : ℕ → ℂ) : block t k F = ∑ n ∈ range k, F (t+n) := by
  simp [block,test_apply]

theorem block_zero (F : ℕ → ℂ) : block 0 k F = ∑ n ∈ range k, F n := by
  simp [block_apply]

theorem block_mass : block t k 1 = k := by simp [block_apply]

theorem block_add (t k j : ℕ) (F : ℕ → ℂ) :
    block t (k+j) F = block t k F + block (t+k) j F := by
  simp only [block_apply,sum_range_add,add_assoc]

variable [NeZero d]

theorem block_eq (hk : k ≤ d) (t c : ℕ) :
    block t k (rawTest d c) = if ((c:ZMod d)-t).val < k then 1 else 0 := by
  have he (n : ℕ) (hn : n ∈ range k) : rawTest d c (t+n) =
      if n = ((c:ZMod d)-t).val then 1 else 0 := by
    have hh := ZMod.val_natCast_of_lt ((mem_range.mp hn).trans_le hk)
    have ha : ((t+n:ℕ):ZMod d) = c ↔ n = ((c:ZMod d)-t).val := by
      rw [Nat.cast_add,add_comm,← eq_sub_iff_add_eq]
      constructor
      · intro h
        rw [← h,hh]
      intro h
      rw [h,ZMod.natCast_zmod_val]
    simp only [rawTest,ha]
  rw [block_apply,sum_congr rfl he]
  simp

theorem block_multiple (c t j : ℕ) :
    block t (d*j) (rawTest d c) = j := by
  induction j with
  | zero => simp [block_apply]
  | succ j ih =>
    rw [Nat.mul_succ,block_add,ih,block_eq le_rfl,ite_eq_left (ZMod.val_lt _),Nat.cast_succ]

theorem block_error (c t k : ℕ) :
    ‖block t k (rawTest d c) - (k:ℂ)/d‖ ≤ 1 := by
  have hd := NeZero.pos d
  have hl := Nat.mod_lt k hd
  have he : (k:ℂ)/d = (↑(k/d:ℕ):ℂ) + (↑(k%d:ℕ):ℂ)/d := by
    have hz : (d:ℂ) ≠ 0 := by positivity
    field_simp
    exact_mod_cast (Nat.div_add_mod k d).symm
  have hb : (↑(k%d:ℕ):ℝ) / d < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast hl
  have hh : block t k (rawTest d c) = block t (d*(k/d)+k%d) (rawTest d c) := by rw [Nat.div_add_mod]
  rw [hh]
  rw [block_add,block_multiple,he,add_sub_add_left_eq_sub,block_eq hl.le]
  split
  · rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast (d:ℕ),
      ← Complex.ofReal_div,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    exact sub_le_self _ (by positivity)
  simp only [zero_sub,norm_neg,norm_div,Complex.norm_natCast]
  exact hb.le

end
end
end Collisions.Marked
