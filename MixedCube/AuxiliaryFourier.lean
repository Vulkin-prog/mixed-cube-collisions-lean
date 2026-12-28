module

public import MixedCube.FarOrbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The uniform additive estimate for a real auxiliary cutoff -/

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


def price (A C : ℝ) := constantCost (49*A*C) + 3600000*A*C

theorem price_one (ha : 1 ≤ A) (hc : 1 ≤ C) : 1 ≤ price A C := by
  unfold price
  exact le_add_of_nonneg_of_le (constant_nonneg (by positivity))
    (one_le_mul_of_one_le_of_one_le (by linarith) hc)

variable (h : Region p X B U V A C a b w₀ Ψ)
include h


theorem Region.fourier [NeZero p] (ξ : ℝ) :
    ‖circle (convolution p U V a b-auxiliary p X B U V a b w₀ Ψ) ξ‖ ≤ price A C*X/√B := by
  rw [model_error h.window h.widths h.data]
  let f := term (𝓕 w₀) Ψ X B (input U V a b) ξ
  have he : ∑ s ∈ closeSet ⌊B⌋₊ ξ, f s + ∑ s ∈ far ⌊B⌋₊ ξ, f s =
      ∑ s ∈ fractions ⌊B⌋₊, f s := sum_filter_add_sum_filter_not ..
  rw [← he,← sub_sub]
  exact (norm_sub_le ..).trans ((add_le_add (h.main ξ) (h.far_sum ξ)).trans_eq (by
    unfold price;ring))

theorem Region.transform [NeZero p] (x : ZMod p) :
    ‖ft (convolution p U V a b-auxiliary p X B U V a b w₀ Ψ) x‖ ≤ price A C/√B := by
  have hp := NeZero.pos p
  have hk := price_one h.left h.right
  have he : X ≤ (p:ℝ) := by linarith [h.data.one,h.data.large]
  rw [cycle_sample,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  exact (h.fourier _).trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (zero_le_one.trans hk)) (by positivity)).trans_eq (by ring))

end
end
end Collisions.Arc
