module

public import MixedCube.GcdCyclic
public import MixedCube.RejectedTriples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Restoring the discarded terms in the actual sum of absolute values -/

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

variable {F₀ : ZMod p₀ → ℂ} {d₀ e₀ k₀ : ℕ}

def localN (w : Stage) (ξ : ℤ → ℂ) (n : ℤ) := if n ∈ dyad w.N then ξ n else 0

def lost (w : Stage) (q : ℤ) :=
  ∑ n ∈ dyad w.N, ∑ m ∈ rejected w, if q ∣ m*n-w.a then (1:ℝ) else 0

theorem lost_sum (w : Stage) : ∑ q ∈ dyad w.Q, lost w q = ((triples w).card:ℝ) := by
  rw [show ((triples w).card:ℝ) = ∑ _ ∈ triples w, (1:ℝ) by simp]
  rw [triples,sum_filter,sum_product]
  simp only [lost,sum_product]

theorem response_le (w : Stage) (hf : ∀ m ∈ dyad w.M, ‖F m‖ ≤ 1)
    (hu : ∀ n ∈ dyad w.N, ‖ξ n‖ ≤ 1) (q : ℤ) :
    ‖response w.M w.N w.a F ξ q - response w.M w.N w.a (clean w F) (localN w ξ) q‖ ≤
      lost w q := by
  rw [response,response,← sum_sub_distrib,lost]
  refine (norm_sum_le ..).trans (sum_le_sum fun n hn => ?_)
  rw [← sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  rw [sum_filter,rejected,sum_filter]
  refine sum_le_sum fun m hm => ?_
  by_cases hg : (m.gcd w.a:ℝ) ≤ w.A
  · simp [localN,hn,clean,hm,hg,not_lt.mpr hg]
  simp only [localN,hn,ite_true,clean,hm,true_and,hg,ite_false,zero_mul,sub_zero,
    not_le.mp hg]
  split
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf m hm)).trans (hu n hn)
  exact le_rfl

theorem restore_raw (w : Stage) (hf : ∀ m ∈ dyad w.M, ‖F m‖ ≤ 1)
    (hu : ∀ n ∈ dyad w.N, ‖ξ n‖ ≤ 1) :
    raw w.M w.N w.Q w.a F ξ ≤
      w.x^4*w.Y^2/w.A + raw w.M w.N w.Q w.a (clean w F) (localN w ξ) := by
  have he : (∑ q ∈ dyad w.Q with IsCoprime q w.a, lost w q) ≤ w.x^4*w.Y^2/w.A := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
      ((lost_sum w).le.trans (triples_card w))
    intro q _ _
    unfold lost
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  refine le_trans ?_ (add_le_add he le_rfl)
  unfold raw
  rw [← sum_add_distrib]
  exact sum_le_sum fun q _ => (norm_le_norm_sub_add _ _).trans
    (add_le_add (response_le w hf hu q) le_rfl)

end
end
end Collisions.Bilinear
