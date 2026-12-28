module

public import MixedCube.LevResidue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Spacing of lifts and of the products of the two residuals -/

namespace Collisions.Levels
open Finset Real Filter Complements Sampling.Cubes Amplification
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open Progressions (Ambient)
open FreeNumerator (Segment Logs phase box upto cover cover_mem cover_pos mem_box circ
  phase_add phase_sub phase_neg phase_norm phase_nat_mul)
open Complements.Central (tau)
variable {ι κ μ : Type*} {S T S₀ : Finset ι} {I J : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z : ℝ}
    {q r c d v u w p i j k l m n b g h e f : ℕ} {a a₁ a₂ k₁ k₂ o o' : ℤ}

variable {x₀ y₀ : (ZMod q)ˣ} {R₀ S₁ : Finset (ZMod q)ˣ}

section
variable [NeZero q]
def rep (x : (ZMod q)ˣ) := (x.val).val

theorem rep_unit (x : (ZMod q)ˣ) : (rep x).Coprime q :=
  (ZMod.isUnit_iff_coprime ..).mp (by rw [rep,ZMod.natCast_zmod_val];exact x.isUnit)

theorem rep_pair (x : (ZMod q)ˣ) : (q:ℤ) ∣ (rep x:ℤ)*rep x⁻¹-1 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [rep]

theorem rep_bound (x : (ZMod q)ˣ) : (rep x:ℝ) ≤ q :=
  by exact_mod_cast (ZMod.val_lt x.val).le

theorem rep_ext (h : rep x₀ = rep y₀) : x₀ = y₀ :=
  Units.ext (ZMod.val_injective q h)

theorem same_gap (hd : 0 < d) (ha : a ≠ 0)
    (hx : ∀ i ∈ S₁, gap q d a k₁ (rep i) = o) :
    (S₁.card:ℝ) ≤ 2*|(a:ℝ)| := by
  have ha' : 1 ≤ |(a:ℝ)| := by exact_mod_cast Int.one_le_abs ha
  have hq := NeZero.pos q
  refine (packing (fun i => (a:ℝ)*rep i) (P:=q) (R:=|(a:ℝ)| * q) (by positivity)
    (by positivity) ?_ ?_).trans ?_
  case refine_3 => rw [mul_div_cancel_right₀ _ (by positivity)];linarith
  · intro i _ j _
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [rep_bound j,
      (show 0 ≤ (rep i:ℝ) by positivity)],by linarith [rep_bound i,
        (show 0 ≤ (rep j:ℝ) by positivity)]⟩) (abs_nonneg _)
  intro i hi j hj hn
  have he : (q:ℤ) ∣ a*((rep i:ℤ)-rep j) := by
    refine ⟨round (turn q d a k₁ (rep i))-round (turn q d a k₁ (rep j)),?_⟩
    have hh := (hx i hi).trans (hx j hj).symm
    unfold gap at hh
    apply mul_left_cancel₀ (show (d:ℤ) ≠ 0 by positivity)
    linear_combination hh
  have hy : (rep i:ℤ)-rep j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast mt rep_ext hn)
  simpa only [Int.cast_natCast,Int.cast_mul,Int.cast_sub,Nat.abs_cast,mul_sub] using
    Bilinear.step_bound he (mul_ne_zero ha hy)

def prodGap (q d : ℕ) [NeZero q] (a b k l : ℤ) (x : (ZMod q)ˣ) :=
  gap q d a k (rep x)*gap q d b l (rep x⁻¹)

theorem prod_class (d : ℕ) (a b k l : ℤ) (i j : (ZMod q)ˣ) :
    (q:ℤ)*d ∣ prodGap q d a b k l i - prodGap q d a b k l j := by
  simpa only [prodGap,sub_sub_sub_cancel_right] using dvd_sub
    (gap_product (rep_pair i) d a b k l) (gap_product (rep_pair j) d a b k l)
end

end
end
end Collisions.Levels
