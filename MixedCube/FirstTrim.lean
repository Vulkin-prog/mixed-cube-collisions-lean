module

public import MixedCube.FirstSavings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Deleting the equal products and all prime obstructions -/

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


def keep (e : Link) :=
  productDiff e ≠ 0 ∧ ¬ e.1.p ∣ e.1.q*e.2.q*e.2.p ∧ ¬ e.2.p ∣ e.1.q*e.2.q*e.1.p

def kept (w : Stage) := (firstPairs w).filter keep

theorem mem_kept : e₁ ∈ kept w ↔ Match w e₁ ∧ keep e₁ := by
  rw [kept,mem_filter,mem_firstPairs]

theorem lost_card (w : Stage) :
    (((firstPairs w) \ (kept w)).card:ℝ) ≤ w.W₀/w.A^20 := by
  have hh (i) (hi : i ∈ firstPairs w \ kept w) := mem_firstPairs.mp (mem_sdiff.mp hi).1
  have ha := w.ap
  have hw := w.Wpos
  have ht : equalCost w + (badCost w + badCost w) ≤ w.W₀/w.A^20 := by
    refine le_trans (add_le_add w.cost_equal (add_le_add w.cost_bad w.cost_bad)) ?_
    have he := div_le_div_of_nonneg_left hw.le (by positivity : 0 < w.A^21)
      (pow_le_pow_right₀ w.aone (by decide : 21 ≤ 23))
    refine le_trans (add_le_add_right (add_le_add he he) _) ?_
    field_simp
    linarith [w.large,w.xa]
  refine le_trans (Determinant.partition_count (fun e => productDiff e = 0)
    (fun I hI => equal_products fun i hi => hh i (hI hi)) ?_) ht
  intro I hI hn
  refine Determinant.partition_count (fun i => i.1.p ∣ i.1.q*i.2.q*i.2.p)
    (fun J hJ => obstruction_1 (fun i hi => hh i (hI (hJ hi))) (fun i hi => hn i (hJ hi))) ?_
  intro J hJ h₁
  refine obstruction_2 (fun i hi => hh i (hI (hJ hi))) (fun i hi => hn i (hJ hi)) ?_
  intro i hi
  by_contra he
  exact (mem_sdiff.mp (hI (hJ hi))).2 (mem_kept.mpr ⟨hh i (hI (hJ hi)),
    hn i (hJ hi),h₁ i hi,he⟩)

theorem signal_bound (hf : Controlled w F) (hγ : ∀ q, ‖γ q‖ ≤ 1) (a : Atom) :
    ‖signalA F γ a‖ ≤ 1 := by
  rw [signalA,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hγ _)).trans (hf.1 _)

theorem first_trim (hf : Controlled w F) (hγ : ∀ q, ‖γ q‖ ≤ 1) :
    ‖∑ e ∈ firstPairs w, doubled (signalA F γ) e‖ ≤ w.W₀/w.A^20 +
      ‖∑ e ∈ kept w, doubled (signalA F γ) e‖ := by
  refine trim (filter_subset _ _) _ ?_ (lost_card w)
  intro e _
  rw [doubled,norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (signal_bound hf hγ _)).trans (signal_bound hf hγ _)

end
end
end Collisions.Bilinear
