module

public import MixedCube.TupleLengths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The estimate with actual lengths and a fixed ratio of exponents -/

namespace Collisions.Lengths
open Finset Real Filter
open scoped Classical

@[expose] public section
noncomputable section

open FreeNumerator (Segment box)
open FreeNumerator.Conduct (chiDelta)
open Complements.Central (tau)
open Progressions (Classes IntervalSide productTest totalPower DivisorBox)

variable {Y C η : ℝ} {k : ℕ} {I : Finset ℕ}

theorem tuple_eq (Y : ℝ) (p : List Side) (g : ℕ → ℂ) :
    tuple p g = productTest (p.map (coordinates Y)) g := by
  induction p generalizing g with
  | nil => exact (Progressions.atOne_apply g).symm
  | cons r p ih =>
    rw [tuple,List.map_cons,productTest,Progressions.combine_apply,
      Progressions.Side.value,Progressions.onSet_apply]
    exact sum_congr rfl fun i _ => congrArg (r.coeff i * ·) (ih _)

theorem error_eq (p : List Side) (Y U W Q : ℝ) :
    error p U W Q = Progressions.cost (productTest (p.map (coordinates Y))) U W Q := by
  unfold error
  simp_rw [tuple_eq Y]
  rfl

/-- Proposition 14.1 with the lengths as given, any fixed number of factors
and the saving exponent equal to one fifth of the height exponent. -/
theorem natural_lengths (hl : 0 < η) (hu : η < 1/19200) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ξ →
      ∃ ω : ℝ, 0 < ω ∧ ∀ (j : ℕ) (B C : ℝ) (k : ℕ), 1 ≤ B →
        ∀ᶠ X : ℝ in atTop, ∀ Y Q W : ℝ, X ≤ B*Y → Y ≤ B*X →
          0 < Q → Q ≤ X^(1/2+η) → X^ν ≤ W → W ≤ X^(2*ν) →
          ∀ p : List Side, p.length ≤ j → Layout Y C k p →
            error p (X^ω) W Q ≤ X^(1-ω/5) := by
  obtain ⟨μ,ξ,hm,hm',hξ,h⟩ := Progressions.rectangular_uniform η hl hu
  refine ⟨ξ,hξ,?_⟩
  intro ν hn hn'
  obtain ⟨ω,ho,_,h⟩ := h ν hn hn'
  refine ⟨ω/2,by positivity,?_⟩
  intro j B C k hb
  obtain ⟨z,hz,h⟩ := h j
  obtain ⟨A,hA⟩ := eventually_atTop.1 (Progressions.box_mild hz C k)
  filter_upwards [h,eventually_gt_atTop B,
    eventually_rpow_dominates B (show 1-μ < 1 by linarith),
    eventually_rpow_dominates B (show 1-ω/5 < 1-ω/2/5 by linarith),
    (tendsto_rpow_atTop (by linarith : 0 < 1-μ)).eventually (eventually_ge_atTop A)]
    with X hx hB h₁ h₂ h₃ Y Q W hL hR hq hQ hw hW p hp hh
  have hX : 0 < X := by linarith
  have hy : 1 < Y := by nlinarith
  rw [Real.rpow_one] at h₁
  have he : X^(1-μ) ≤ Y := le_of_mul_le_mul_left (h₁.trans hL) (by linarith : 0 < B)
  have he' : Y ≤ X^2 := hR.trans (by nlinarith)
  rw [error_eq p Y]
  have hc := hA Y (h₃.trans he) _ (hh.convert hy)
  refine (hx Y he he' Q W hq hQ hw hW _ (by rwa [List.length_map]) hc).trans ?_
  rw [Real.rpow_sub hX,Real.rpow_one,← mul_div_assoc] at h₂
  exact (div_le_div_of_nonneg_right hR (by positivity)).trans h₂

end
end
end Collisions.Lengths
