module

public import MixedCube.LevInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Uniform reciprocal peak bound at one modulus -/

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

theorem reciprocal_peaks (hx : Scope X Z) (hd : 0 < d) (hp : 0 ≤ H)
    (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0)
    (hl : d*|(a₁:ℝ)| < q) (hl' : d*|(a₂:ℝ)| < q)
    (hu : ((q:ℝ)*d)^2 ≤ X^20) (k₁ k₂ : ℤ) :
    (∑ i : (ZMod q)ˣ, both d a₁ a₂ k₁ k₂ H i) ≤
      16*Z^2*|(a₁:ℝ)| * (H^2+q*(d:ℝ)) := by
  let f := prodGap q d a₁ a₂ k₁ k₂
  have hq := NeZero.pos q
  have hz := hx.zp
  have hb (i : (ZMod q)ˣ) : f i ≠ 0 :=
    mul_ne_zero (gap_ne (rep_unit i) hd h₁ hl _) (gap_ne (rep_unit i⁻¹) hd h₂ hl' _)
  have hc (i : (ZMod q)ˣ) : |(f i:ℝ)| ≤ ((q:ℝ)*d)^2 := product_small hq hd i
  rw [show 16*Z^2*|(a₁:ℝ)| * (H^2+q*(d:ℝ)) = Z*(16*Z*|(a₁:ℝ)| * (H^2+q*(d:ℝ))) by ring]
  refine decompose (f₀:=fun i => (f i).natAbs) hx (sq_nonneg _) hu
    (fun i _ => ⟨Int.natAbs_pos.mpr (hb i),by simpa using hc i⟩) (fun _ _ => both_nn hp _)
    (by positivity) ?_
  intro V hv _
  let S := univ.filter (fun i => (f i).natAbs ∈ box V)
  have he (i) (hi : i ∈ S) : V < |(f i:ℝ)| ∧ |(f i:ℝ)| ≤ 2*V := by
    simpa using (mem_box hv.le).mp (mem_filter.mp hi).2
  have hm := product_count (S₁:=S) (a₂:=a₂) (k₁:=k₁) (k₂:=k₂) hx hd h₁ hv.le
    (fun i hi => ⟨hb i,(hc i).trans hu,(he i hi).2⟩)
  refine (sum_le_sum (s:=S) (fun i hi => both_le hp hd hv i (he i hi).1.le)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans
    (scale_charge hz.le (by positivity) hv (abs_nonneg _) H)

end
end
end Collisions.Levels
