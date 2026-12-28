module

public import MixedCube.RowCoprime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Counting choices with nonconstant weights -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ μ : Type*} {s₀ t₀ : Finset ι} {f : ι → κ} {g₀ : ι → μ}
  {a b c d p q r s t u v g k l m n z e j h : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ S ρ : ℝ} {p₀ m₀ i₀ j₀ : ℕ}

variable {w : Stage} {e₁ e₂ e₃ : Link} {z₁ z₂ : Atom} {F ξ γ : ℤ → ℂ}
  {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
  {m₁ m₂ n₁ n₂ q₁ q₂ p₁ p₂ r₁ r₂ j₁ j₂ k₁ k₂ b₁ b₂ : ℤ}

variable {I₁ I₂ I₃ : Finset Link} {F₁ F₂ : Finset Atom} {w₁ w₂ : Stage}
  {l₁ l₂ u₁ u₂ s₁ s₂ t₁ t₂ : ℤ}

variable {o o₁ o₂ o₃ : Row} {O O₁ O₂ : Finset Row} {r₀ : ℤ}


theorem sum_choices [DecidableEq κ] (hf : Ways s₀ f M) (hn : 0 ≤ N)
    {v : ι → ℝ}
    (h : ∀ i ∈ s₀, ∀ I ⊆ s₀, (∀ j ∈ I, f j = f i) → (∑ j ∈ I, v j) ≤ N) :
    (∑ i ∈ s₀, v i) ≤ M*N := by
  rw [← sum_fiberwise_of_maps_to (t := s₀.image f) (f := v) (g := f)
    (fun i hi => mem_image_of_mem f hi)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hf hn)
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun b hb => ?_
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  exact h i hi _ (filter_subset _ _) fun _ hj => (mem_filter.mp hj).2

theorem norm_choices [DecidableEq κ] (hf : Ways s₀ f M) (hn : 0 ≤ N)
    {v : ι → ℂ}
    (h : ∀ i ∈ s₀, ∀ I ⊆ s₀, (∀ j ∈ I, f j = f i) →
      (∀ j ∈ s₀, f j = f i → j ∈ I) → ‖∑ j ∈ I, v j‖ ≤ N) :
    ‖∑ i ∈ s₀, v i‖ ≤ M*N := by
  rw [← sum_fiberwise_of_maps_to (t := s₀.image f) (f := v) (g := f)
    (fun i hi => mem_image_of_mem f hi)]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hf hn))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun b hb => ?_
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  exact h i hi _ (filter_subset _ _) (fun _ hj => (mem_filter.mp hj).2)
    (fun _ hj he => mem_filter.mpr ⟨hj,he⟩)

theorem ways_prime (f : ι → ℤ) (hl : l ∈ w.pool)
    (hf : ∀ i ∈ s₀, f i ∈ w.pool)
    (he : ∀ i ∈ s₀, ∀ j ∈ s₀, l ∣ f i - f j) :
    Ways s₀ f 65 := by
  have hp := Stage.pool_pos hl
  have ha := Stage.pool_large hl
  refine le_trans ?_ (show 1+64*w.L/|(l:ℝ)| ≤ 65 by
    have := (div_le_iff₀ (w.lp.trans ha)).mpr
      (show 64*w.L ≤ 64*|(l:ℝ)| by linarith)
    linarith)
  refine packing (fun z : ℤ => (z:ℝ)) (by positivity) (by linarith [w.lp]) ?_ ?_
  · intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    linarith [(Stage.pool_prime (hf i hi)).2.2,(Stage.pool_prime (hf j hj)).2.1,w.lp]
  intro a ha b hb hab
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  rw [← Int.cast_sub]
  exact step_bound (he i hi j hj) (sub_ne_zero.mpr hab)

theorem weighted_drop (v : ι → ℕ) (hv : ∀ i ∈ s₀, 0 < v i) :
    (s₀.card:ℝ) ≤ ∑ i ∈ s₀, (v i:ℝ) := by
  rw [← mul_one (s₀.card:ℝ),← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i hi => by exact_mod_cast hv i hi

end
end
end Collisions.Bilinear
