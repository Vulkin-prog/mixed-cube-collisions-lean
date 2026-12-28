module

public import MixedCube.LevChord
public import MixedCube.SmallClasses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! # Separation and energy of a difference column -/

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
variable {b₁ b₂ : ℤ} {I₁ I₂ : Finset ℕ} {S₂ S₃ : Finset (ℕ × ℕ)} {f₂ : ℕ × ℕ → ℕ}
    {a₂' : ℕ × ℕ → ℂ} {i₁ i₂ : ℕ} {p₁ p₂ : ℕ × ℕ}

theorem chord_spacing (hu : 0 < u) (hb : a₂ ≠ 0) (hc : u.Coprime v) (ha : a₁ ≠ 0)
    (he : chord u v a₁ a₂ p₁ = chord u v a₁ a₂ p₂) (hne : p₁ ≠ p₂) :
    (u:ℝ) ≤ |(a₁:ℝ)*p₁.1 - a₁*p₂.1| := by
  have he' : (a₁*p₁.1 - a₁*p₂.1)*v = (a₂*p₂.2 - a₂*p₁.2)*u := by
    unfold chord at he;linear_combination he
  have hd : (u:ℤ) ∣ a₁*p₁.1 - a₁*p₂.1 := by
    have hh : (u:ℤ) ∣ (a₁*p₁.1 - a₁*p₂.1)*v := by rw [he']; exact dvd_mul_left _ _
    rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at hh
    exact Int.natCast_dvd.mpr (hc.dvd_of_dvd_mul_right hh)
  have hn : a₁*(p₁.1:ℤ) - a₁*p₂.1 ≠ 0 := by
    intro h
    rw [h,zero_mul] at he'
    exact hne (Prod.ext (Int.natCast_inj.mp (mul_left_cancel₀ ha (sub_eq_zero.mp h)))
      (Int.natCast_inj.mp (mul_left_cancel₀ hb (sub_eq_zero.mp
        ((mul_eq_zero.mp he'.symm).resolve_right (by positivity)))).symm))
  simpa using Bilinear.step_bound hd hn

theorem pitch_count (hu : 0 < u) (hb : a₂ ≠ 0) (hc : u.Coprime v) (ha : a₁ ≠ 0)
    (hi : Row H I₁) (hs : S₂ ⊆ I₁ ×ˢ I₂)
    (hh : ∀ p ∈ S₂, 0 ≤ chord u v a₁ a₂ p) (hp : 0 ≤ H) (i : ℕ) :
    ((slice S₂ (pitch u v a₁ a₂) i).card:ℝ) ≤ 1 + 2*|(a₁:ℝ)| * H/u := by
  let S := slice S₂ (pitch u v a₁ a₂) i
  have he (p) (hp : p ∈ S) : chord u v a₁ a₂ p = i :=
    (pitch_cast (hh _ (mem_filter.mp hp).1)).symm.trans (by rw [(mem_filter.mp hp).2])
  have ht (p) (hp : p ∈ S) : |(a₁:ℝ)*p.1| ≤ |(a₁:ℝ)| * H := by
    rw [abs_mul,show |(p.1:ℝ)| = (p.1:ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hi.high _ (mem_product.mp (hs (mem_filter.mp hp).1)).1)
      (abs_nonneg _)
  apply packing (fun p => (a₁:ℝ)*p.1) (by positivity) (by positivity)
  · intro p h q k
    linarith [(abs_le.mp (ht p h)).2,(abs_le.mp (ht q k)).1]
  exact fun p h q k => chord_spacing hu hb hc ha ((he p h).trans (he q k).symm)

end
end
end Collisions.Levels
