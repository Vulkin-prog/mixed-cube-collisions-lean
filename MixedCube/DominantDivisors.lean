module

public import MixedCube.FourMobius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # A single four-divisor sum pays for the complete expansion -/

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

variable {i₁ i₂ : Code} {z₆ z₇ z₈ : Four} {D₅ D₆ D₇ : Finset Four} {e₀ c₀ : ℕ}

variable {v₄ v₅ v₆ : Values} {b₃ b₄ : Bool} {η₁ η₂ η₃ : Bool × Bool}
    {π₄ π₅ : Pattern × Pattern} {I₄ I₅ : Finset (Pattern × Pattern)} {z₉ z₁₀ : Point × Point}

variable {θ θ₁ θ₂ : Packet} {σ₀ σ₁ : (Bool × Bool) × (Bool × Bool)} {x y : Point}
    {B₁ B₂ : Finset (Point × Point)}

variable {φ φ₁ φ₂ : (ℕ × ℕ) × (ℕ × ℕ)} {f₁ f₂ : ℕ × ℕ}
    {d₁ d₂ d₃ d₄ : ℕ}


theorem ds_nonempty (w : Stage) : (ds₄ w.a).Nonempty := by
  have he : 1 ∈ ds w.a := (mem_ds w.ne).mpr (by simp)
  have ht : ((1,1) : ℕ × ℕ) ∈ ds₂ w.a := mem_product.mpr (And.intro he he)
  exact ⟨((1,1),(1,1)),mem_product.mpr ⟨ht,ht⟩⟩

theorem ds_size (w : Stage) : ((ds₄ w.a).card:ℝ) ≤ w.x^4 := by
  have hh := w.budget.tau w.a.natAbs
    (by simpa using w.a_le.trans (w.ymono (by decide : 4 ≤ 20)))
  rw [ds₄,ds₂,ds,card_product,card_product,Nat.cast_mul,Nat.cast_mul,
    ← sq,← sq,← pow_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hh 4

theorem ds_bound (i : (ℕ × ℕ) × (ℕ × ℕ)) : ‖mu₄ i‖ ≤ 1 := by
  have hh (j : ℕ × ℕ) : ‖mu₂ j‖ ≤ 1 := by
    rw [mu₂,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mu_le _)).trans (mu_le _)
  rw [mu₄,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hh _)).trans (hh _)

theorem dominant (w : Stage) (θ : Packet) (F : ℤ → ℂ) :
    ∃ i ∈ ds₄ w.a, ‖∑ z ∈ Packet.points w θ, θ.weight F z‖ ≤
      w.x^4 * ‖∑ z ∈ selected w θ i, θ.weight F z‖ := by
  obtain ⟨i,hi,hu⟩ := exists_max_image _ (fun j => ‖∑ z ∈ selected w θ j, θ.weight F z‖)
    (ds_nonempty w)
  refine ⟨i,hi,?_⟩
  rw [mu_expansion]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (ds_size w) (norm_nonneg _)))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun j hj => by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ds_bound _)).trans (hu _ hj)

theorem mem_ds₄ : φ ∈ ds₄ a ↔ (φ.1.1 ∈ ds a ∧ φ.1.2 ∈ ds a) ∧
    (φ.2.1 ∈ ds a ∧ φ.2.2 ∈ ds a) := by
  simp only [ds₄,ds₂,mem_product]

theorem ds_pos (hi : i₀ ∈ ds a) : 0 < i₀ := Nat.pos_of_mem_divisors hi

end
end
end Collisions.Bilinear
