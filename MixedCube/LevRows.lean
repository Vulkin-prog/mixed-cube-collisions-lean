module

public import MixedCube.LevCrossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Geometric cancellation on a row and all its tails -/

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
    {q r c d v u w p i j k l m n b g e f : ℕ} {a a₁ a₂ k₁ k₂ o o' : ℤ}

variable {x₀ y₀ : (ZMod q)ˣ} {R₀ S₁ : Finset (ZMod q)ˣ}
variable {f₀ : ι → ℕ} {u₀ : ι → ℝ} {a₀ : ι → ℂ}
variable {b₁ b₂ : ℤ} {I₁ I₂ : Finset ℕ} {S₂ S₃ : Finset (ℕ × ℕ)} {f₂ : ℕ × ℕ → ℕ}
    {a₂' : ℕ × ℕ → ℂ} {i₁ i₂ : ℕ} {p₁ p₂ : ℕ × ℕ}

theorem Row.tail (hi : Row H I) (i : ℕ) : Row H (I.filter fun j => i < j) :=
  ⟨fun _ hj => hi.pos _ (mem_filter.mp hj).1,fun _ hj => hi.high _ (mem_filter.mp hj).1,
   fun _ hj _ hk _ hm hn => mem_filter.mpr
     ⟨hi.convex _ (mem_filter.mp hj).1 _ (mem_filter.mp hk).1 _ hm hn,
       (mem_filter.mp hj).2.trans_le hm⟩⟩

theorem Row.geometric (hi : Row H I) (x : ℝ) :
    ‖∑ i ∈ I, phase (i*x)‖ * (2*circ x) ≤ 1 := by
  have ha : FreeNumerator.AP I 1 :=
    ⟨fun _ _ _ _ => by simp [Nat.ModEq,Nat.mod_one],fun i hi' j hj k h h' _ =>
      hi.convex i hi' j hj k h h'⟩
  obtain ⟨i,he⟩ := ha.sum (by decide : 0 < 1) (fun m => phase (m*x))
  simp only [mul_one,Nat.cast_add,add_mul,phase_add,phase_nat_mul,← mul_sum] at he
  simp_rw [phase_nat_mul]
  rw [he,norm_mul,norm_pow,phase_norm,one_pow,one_mul]
  let S := ∑ m ∈ range I.card, phase x ^ m
  have h : ‖S‖ * ‖phase x-1‖ ≤ 2 := by
    rw [← norm_mul,show S*(phase x-1) = phase x ^ I.card - 1 from geom_sum_mul _ _]
    exact (norm_sub_le ..).trans (by simp [norm_pow]; norm_num)
  have hh := (mul_le_mul_of_nonneg_left (FreeNumerator.chord x) (norm_nonneg S)).trans h
  change ‖S‖ * (2*circ x) ≤ _
  linarith

theorem Row.peak (hi : Row H I) (hp : 0 ≤ H) (x : ℝ) :
    ‖∑ i ∈ I, phase (i*x)‖ ≤ amplifier H x := by
  have h : ‖∑ i ∈ I, phase (i*x)‖ ≤ H := by
    refine (norm_sum_le ..).trans ?_
    simpa only [phase_norm,sum_const,nsmul_eq_mul,mul_one] using hi.card hp
  unfold amplifier
  split
  · exact h
  next he =>
    have hg := hi.geometric x
    have hc : 0 < circ x := lt_of_le_of_ne (abs_nonneg _) (Ne.symm he)
    exact le_min h (by rw [← one_div,le_div_iff₀ hc];nlinarith [norm_nonneg (∑ i ∈ I, phase (i*x))])

end
end
end Collisions.Levels
