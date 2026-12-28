module

public import MixedCube.SignalTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Finite summation against a decreasing positive weight -/

namespace Collisions.Zero
open Finset Real Filter Complements Plane Columns Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}


variable {s : Finset ι} {f : ι → ℂ} {g : ι → ℝ} {a₀ : ι → ℤ}

theorem order_sum (hb : 0 ≤ B) (hu : 0 ≤ U) (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ U)
    (ht : ∀ i ∈ s, ∀ j ∈ s, a₀ i ≤ a₀ j → g j ≤ g i)
    (hf : ∀ t : ℤ, ‖∑ i ∈ s with a₀ i < t, f i‖ ≤ B) :
    ‖∑ i ∈ s, (g i:ℂ)*f i‖ ≤ U * B := by
  induction s using Finset.strongInductionOn generalizing g U with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · simpa [h] using mul_nonneg hu hb
    obtain ⟨i,hi,hm⟩ := exists_max_image s a₀ h
    let r := s.filter (fun j => a₀ j < a₀ i)
    have hr : r ⊂ s := ⟨filter_subset _ _,fun h => (lt_irrefl _ (mem_filter.mp (h hi)).2)⟩
    have hh := hf (a₀ i+1)
    rw [filter_true_of_mem (fun j hj => by exact Int.lt_add_one_iff.mpr (hm j hj))] at hh
    have he : ∑ j ∈ s, (g j:ℂ)*f j =
        (g i:ℂ)*(∑ j ∈ s, f j) + ∑ j ∈ r, ((g j - g i:ℝ):ℂ)*f j := by
      unfold r
      rw [mul_sum,sum_filter,← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      split
      · push_cast;ring
      · next hji =>
        have hjg := (ht i hi j hj (le_of_not_gt hji)).antisymm (ht j hj i hi (hm _ hj))
        rw [hjg,add_zero]
    rw [he]
    have hc := (hg i hi)
    have h₀ : 0 ≤ U-g i := sub_nonneg.mpr hc.2
    have hu' := ih r hr h₀ (g := fun j => g j - g i)
      (fun j hj => ⟨sub_nonneg.mpr (ht j (hr.1 hj) i hi (hm _ (hr.1 hj))),
        sub_le_sub_right (hg _ (hr.1 hj)).2 _⟩)
      (fun j hj k hk he => sub_le_sub_right (ht j (hr.1 hj) k (hr.1 hk) he) _)
      (fun t => by simpa [r,filter_filter,lt_min_iff] using hf (min (a₀ i) t))
    refine (norm_add_le _ _).trans ((add_le_add (b := g i * B) ?_ hu').trans_eq (by ring))
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc.1]
    exact mul_le_mul_of_nonneg_left hh hc.1

end
end
end Collisions.Zero
