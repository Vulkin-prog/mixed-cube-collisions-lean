module

public import MixedCube.LevDyads
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The reciprocal correlation of two rational peaks -/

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
variable {f₀ : ι → ℕ} {u₀ : ι → ℝ} {a₀ : ι → ℂ}

variable [NeZero q]
def peakAt (d : ℕ) (a k : ℤ) (H : ℝ) (i : (ZMod q)ˣ) :=
  amplifier H (turn q d a k (rep i))

def both (d : ℕ) (a b k l : ℤ) (H : ℝ) (i : (ZMod q)ˣ) :=
  peakAt d a k H i * peakAt d b l H i⁻¹

omit [NeZero q] in
theorem peak_nn (hp : 0 ≤ H) (i : (ZMod q)ˣ) :
    0 ≤ peakAt d a₁ k₁ H i := amp_nn hp _

omit [NeZero q] in
theorem both_nn (hp : 0 ≤ H) (i : (ZMod q)ˣ) :
    0 ≤ both d a₁ a₂ k₁ k₂ H i := mul_nonneg (peak_nn hp _) (peak_nn hp _)

theorem product_small (hq : 0 < q) (hd : 0 < d) (i : (ZMod q)ˣ) :
    |(prodGap q d a₁ a₂ k₁ k₂ i:ℝ)| ≤ ((q:ℝ)*d)^2 := by
  rw [prodGap,Int.cast_mul,abs_mul,pow_two]
  have he (a k : ℤ) (j : ℕ) : |(gap q d a k j:ℝ)| ≤ (q:ℝ)*d := by
    rw [gap_size hq hd]
    exact mul_le_of_le_one_right (by positivity) ((abs_sub_round _).trans (by norm_num))
  exact mul_le_mul (he ..) (he ..) (abs_nonneg _) (by positivity)

theorem both_le (hp : 0 ≤ H) (hd : 0 < d) (hv : 0 < V) (i : (ZMod q)ˣ)
    (hi : V ≤ |(prodGap q d a₁ a₂ k₁ k₂ i:ℝ)|) :
    both d a₁ a₂ k₁ k₂ H i ≤ min (H^2) (((q:ℝ)*d)^2/V) := by
  have hq := NeZero.pos q
  refine le_min ?_ ((le_div_iff₀ hv).mpr ?_)
  · rw [both,pow_two]
    exact mul_le_mul (amp_le ..) (amp_le ..) (peak_nn hp _) hp
  refine (mul_le_mul_of_nonneg_left hi (both_nn hp i)).trans ?_
  rw [both,prodGap,Int.cast_mul,abs_mul,mul_mul_mul_comm,pow_two]
  exact mul_le_mul (amp_gap hq hd ..) (amp_gap hq hd ..)
    (mul_nonneg (amp_nn hp _) (abs_nonneg _)) (by positivity)

theorem scale_charge (hz : 0 ≤ Z) (hp : 0 < P) (hv : 0 < V) (ha : 0 ≤ A) (H : ℝ) :
    (1+4*V/P)*(2*Z*(2*A)) * min (H^2) (P^2/V) ≤
      16*Z*A*(H^2+P) := by
  have ht := mul_le_mul_of_nonneg_left (min_le_right (H^2) (P^2/V))
    (show 0 ≤ 4*V/P by positivity)
  have he := ((add_le_add (min_le_left (H^2) (P^2/V)) ht).trans_eq
    (show H^2+4*V/P*(P^2/V) = H^2+4*P by field_simp))
  convert mul_le_mul_of_nonneg_left (he.trans (show H^2+4*P ≤ 4*(H^2+P) by nlinarith))
    (show 0 ≤ 4*Z*A by positivity) using 1 <;> ring

end
end
end Collisions.Levels
