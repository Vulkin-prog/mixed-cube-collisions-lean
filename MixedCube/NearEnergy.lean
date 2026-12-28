module

public import MixedCube.WeightedNorm
public import MixedCube.RemoteEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Energy of the central discrepancy without a maximal inequality -/

namespace Collisions.Arc
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model FourierModel Filter MeasureTheory
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate FourierTransform SchwartzMap Topology

variable {p R q d l r i j g k w z : ℕ} {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ} {s : RationalPoint}
    {Y : Series ι} {P : ℕ → ℂ} {t u v y : ℝ} {w₀ g₀ : 𝓢(ℝ, ℂ)}


def primary (g : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℂ) (X B : ℝ) (Y : Series ι) (ξ : ℝ) :=
  transformInput Y ξ - ∑ s ∈ closeSet ⌊B⌋₊ ξ, term g Ψ X B Y ξ s

variable (h : Region p X B U V A C a b w₀ Ψ)
include h


theorem Region.primary_formula (ξ : ℝ) (Y : Series ι) :
    ∃ P : ℕ → ℂ, Variation X (25*A*C) P ∧
      primary (𝓕 w₀) Ψ X B Y ξ = weightedInput Y ξ P := by
  have ha := h.left
  have hc := h.right
  have hx := zero_lt_one.trans_le h.data.one
  by_cases hh : (closeSet ⌊B⌋₊ ξ).Nonempty
  · obtain ⟨s,hs⟩ := hh
    have he : closeSet ⌊B⌋₊ ξ = {s} := eq_singleton_iff_unique_mem.mpr
      ⟨hs,fun v hv => card_le_one.mp (close_card _ _) v hv s hs⟩
    have ht := h.widths _ (mem_fractions.mp (mem_filter.mp hs).1).1
    have hv := error_variation ht (ξ-rationalPoint s)
    refine ⟨fun i => 1-response (𝓕 w₀) Ψ X (length B s.1) (ξ-rationalPoint s) i,
      ⟨hv.positive,?_,?_⟩,?_⟩
    · rw [norm_sub_rev];exact hv.last
    · intro i hi
      have hh := hv.step i hi
      simp only [sub_sub_sub_cancel_right] at hh
      rw [sub_sub_sub_cancel_left,norm_sub_rev]
      exact hh
    rw [primary,he,sum_singleton]
    simp only [term,responseAt,weightedInput,transformInput,mul_sub,mul_one,sum_sub_distrib]
  refine ⟨fun _ => 1,⟨by positivity,?_,?_⟩,?_⟩
  · rw [norm_one];exact one_le_mul_of_one_le_of_one_le (by linarith) hc
  · intro _ _;rw [sub_self,norm_zero];positivity
  simp only [primary,not_nonempty_iff_eq_empty.mp hh,sum_empty,sub_zero,
    weightedInput,mul_one,transformInput]

theorem Region.near_energy [NeZero p] (ht : 0 ≤ T)
    (hc : ∀ x, ‖convolution p U V a b x‖ ≤ T) :
    two univ (fun x : ZMod p => ‖primary (𝓕 w₀) Ψ X B (input U V a b) (frac x)‖) ≤
      5*(25*A*C)*(p*T) := by
  have := h.left
  have := h.right
  exact weighted_norm h.data.source ht (by positivity)
    (prefix_norm (zero_lt_one.trans_le h.data.one_left) (zero_lt_one.trans_le h.data.one_right)
      (by linarith [h.data.large,h.data.product,h.data.one]) ht hc)
    (fun x => h.primary_formula _ _)

end
end
end Collisions.Arc
