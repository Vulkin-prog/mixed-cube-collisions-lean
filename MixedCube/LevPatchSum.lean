module

public import MixedCube.LevPatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Summing full cells and counting the remaining points -/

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
variable {r₀ : ℤ × ℤ}

theorem patch_sum (hf : 0 < F) (x y : ℝ) (I J : Finset ℕ) (f : ℕ × ℕ → ℂ) :
    (∑ p ∈ I ×ˢ J with 0 < x*p.1+y*p.2, f p) =
      (∑ r ∈ keys F x y I J, ∑ p ∈ patch F x y I J r, f p) +
      (∑ p ∈ thin F x y I J, f p) := by
  let S := (I ×ˢ J).filter fun p => 0 < x*p.1+y*p.2
  let P (p : ℕ × ℕ) := far (label F x y p)
  have he (p) (hp : p ∈ S.filter P) : label F x y p ∈ keys F x y I J := by
    obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hl,mem_image_of_mem _ hr⟩,
      (mem_filter.mp hp).2⟩
  have hh (r) (hr : r ∈ keys F x y I J) :
      (S.filter P).filter (fun p => label F x y p = r) = patch F x y I J r := by
    ext p
    have hu := (mem_filter.mp hr).2
    refine ⟨fun hp => mem_patch.mpr
      ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1,(mem_filter.mp hp).2⟩,fun hp => ?_⟩
    obtain ⟨hi,hj⟩ := mem_patch.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hi,
      (far_pos hf hu).trans (far_range hf hu hp).1⟩,by unfold P;rw [hj];exact hu⟩,hj⟩
  have ht : S.filter (fun p => ¬P p) = thin F x y I J := by
    ext p;simp [S,P,thin,and_assoc]
  rw [← sum_filter_add_sum_filter_not S P f,ht,← sum_fiberwise_of_maps_to he]
  exact congrArg (· + _) (sum_congr rfl fun r hr => by rw [hh r hr])

theorem thin_card (hf : 0 < F) (hy : 0 < |y|) (I J : Finset ℕ) (x : ℝ) :
    ((thin F x y I J).card:ℝ) ≤ I.card*(1+5*F/|y|) := by
  apply fibre_sum Prod.fst (fun _ hp => (mem_product.mp (mem_filter.mp hp).1).1)
  intro i _
  refine packing (fun p => x*p.1+y*p.2) hy (by positivity) ?_ ?_
  · intro p hp q hq
    linarith [(thin_range hf (mem_filter.mp hp).1).2,(thin_range hf (mem_filter.mp hq).1).1]
  intro p hp q hq hn
  have he : p.1 = q.1 := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
  have hh : p.2 ≠ q.2 := fun h => hn (Prod.ext he h)
  rw [he,add_sub_add_left_eq_sub,← mul_sub,abs_mul]
  apply le_mul_of_one_le_right hy.le
  have hj : 1 ≤ |(p.2:ℝ)-q.2| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (show (p.2:ℤ) ≠ q.2 by exact_mod_cast hh))
  exact hj

end
end
end Collisions.Levels
