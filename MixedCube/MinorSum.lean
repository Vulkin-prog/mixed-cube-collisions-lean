module

public import MixedCube.SecondConclusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Weighted fibres and the signed harmonic cost of minors -/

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

variable {D₂ D₃ D₄ : Finset (Row × Row)} {z₃ z₄ z₅ : Row × Row}
  {F₀ : ZMod p₀ → ℂ}


theorem scale_choices [DecidableEq κ] (f : ι → κ) (v : κ → ℝ) (u : ι → ℝ)
    (hv : ∀ i ∈ s₀, 0 ≤ v (f i)) (hh : ∀ i ∈ s₀,
      ∀ I ⊆ s₀, (∀ j ∈ I, f j = f i) → (∑ j ∈ I, u j) ≤ M) :
    (∑ i ∈ s₀, v (f i)*u i) ≤ (∑ a ∈ s₀.image f, v a)*M := by
  rw [← sum_fiberwise_of_maps_to (t := s₀.image f) (g := f)
    (fun i hi => mem_image_of_mem f hi),sum_mul]
  refine sum_le_sum fun b hb => ?_
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hh i hi _ (filter_subset _ _) (fun _ hj => (mem_filter.mp hj).2)) (hv i hi))
  rw [mul_sum]
  exact sum_le_sum fun j hj => by rw [(mem_filter.mp hj).2]

theorem harmonic_minor (w : Stage) (I : Finset ℤ)
    (hi : ∀ d ∈ I, d ≠ 0 ∧ |(d:ℝ)| ≤ w.Y^20) :
    ∑ d ∈ I, |(d:ℝ)|⁻¹ ≤ 2*w.x^10 := by
  let T := Icc 1 ⌊w.Y^20⌋₊
  have ht (d : ℤ) (hd : d ∈ I) : d.natAbs ∈ T := by
    refine mem_Icc.mpr ⟨Int.natAbs_pos.mpr (hi d hd).1,Nat.le_floor ?_⟩
    simpa using (hi d hd).2
  rw [← sum_fiberwise_of_maps_to ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (w.reserve.harmonic (Nat.floor_le (by positivity : 0 ≤ w.Y^20))) (by norm_num : (0:ℝ) ≤ 2))
  rw [Peaks.harmonicMass,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hcard : ((I.filter fun d => d.natAbs = i).card:ℝ) ≤ 2 := by
    have hu : (I.filter fun d => d.natAbs = i) ⊆ {(i:ℤ),-(i:ℤ)} := by
      intro j hj
      have := (mem_filter.mp hj).2
      simp only [mem_insert,mem_singleton]
      omega
    exact_mod_cast (card_le_card hu).trans (card_le_two)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ (i:ℝ)⁻¹))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun j hj => by simp [(mem_filter.mp hj).2.symm]

end
end
end Collisions.Bilinear
