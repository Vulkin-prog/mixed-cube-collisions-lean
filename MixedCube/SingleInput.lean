module

public import MixedCube.ShortFinal
public import MixedCube.UniformReduction

/-! # Reduction to the single remaining range above the square root -/

namespace Collisions.Progressions
open Finset
open scoped Classical

@[expose] public section
noncomputable section

open Filter

def AboveRange :=
  ∀ (ε θ δ ξ ω : ℝ), 0 < θ → θ < 1/19200 → θ < δ → δ < 1/19200 →
    DispersionPlan θ δ ξ ω → 0 < ε → 10^5*ε ≤ ω →
      ∀ᶠ X : ℝ in atTop, AboveEstimate X ε θ ω δ ξ

theorem dispersions_of_above (h : AboveRange) : Dispersions := by
  intro ε θ δ ξ ω hp ht hl hr hi he hw
  exact (Marked.short_eventually ht hi he hw).and (h ε θ δ ξ ω hp ht hl hr hi he hw)

theorem uniform_of_above (h : AboveRange) : Uniformity :=
  uniform_reduction (dispersions_of_above h)

end
end
end Collisions.Progressions
