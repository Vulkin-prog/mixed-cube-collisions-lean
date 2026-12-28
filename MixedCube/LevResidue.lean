module

public import MixedCube.Ambient
public import MixedCube.SmallClasses
public import FreeNumerator.Circular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # An integer residue for a rationally shifted frequency -/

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


def turn (q d : ℕ) (a k : ℤ) (i : ℕ) : ℝ := a*i/(q:ℝ) + k/(d:ℝ)

def gap (q d : ℕ) (a k : ℤ) (i : ℕ) : ℤ :=
  d*a*i+q*k-(q:ℤ)*d*round (turn q d a k i)

theorem gap_size (hq : 0 < q) (hd : 0 < d) (a k : ℤ) (i : ℕ) :
    |(gap q d a k i:ℝ)| = q*(d:ℝ)*circ (turn q d a k i) := by
  rw [FreeNumerator.circ,← abs_of_nonneg (by positivity : 0 ≤ (q:ℝ)*d),← abs_mul]
  congr 1
  unfold gap turn
  push_cast
  field_simp

theorem gap_mod (q d : ℕ) (a k : ℤ) (i : ℕ) :
    (gap q d a k i:ZMod q) = d*a*i := by
  simp [gap]

theorem gap_ne (hi : i.Coprime q) (hp : 0 < d) (ha : a ≠ 0) (hl : d*|(a:ℝ)| < q) (k : ℤ) :
    gap q d a k i ≠ 0 := by
  intro he
  have hx : (q:ℤ) ∣ d*a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_mul,Int.cast_natCast]
    exact ((ZMod.isUnit_iff_coprime ..).mpr hi).mul_left_cancel
      (by rw [mul_zero,mul_comm (i:ZMod q),← gap_mod q d a k i,he,Int.cast_zero])
  have hg := Bilinear.step_bound hx (by exact mul_ne_zero (by positivity) ha)
  simp only [Int.cast_mul,Int.cast_natCast,Nat.abs_cast,abs_mul] at hg
  exact hl.not_ge hg

theorem gap_product (h : (q:ℤ) ∣ (i:ℤ)*j-1) (d : ℕ) (a₁ a₂ k₁ k₂ : ℤ) :
    (q:ℤ)*d ∣ gap q d a₁ k₁ i * gap q d a₂ k₂ j -
      ((d:ℤ)^2*a₁*a₂ + (q:ℤ)^2*k₁*k₂) := by
  obtain ⟨t,ht⟩ := h
  let r := round (turn q d a₁ k₁ i)
  let s := round (turn q d a₂ k₂ j)
  refine ⟨d*a₁*a₂*t + a₁*i*k₂ + a₂*j*k₁ -
    r*(d*a₂*j+q*k₂) - s*(d*a₁*i+q*k₁)+q*d*r*s,?_⟩
  unfold gap
  dsimp [r,s]
  linear_combination (d:ℤ)^2*a₁*a₂*ht

end
end
end Collisions.Levels
