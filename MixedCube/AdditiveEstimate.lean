module

public import MixedCube.UniformInputs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Lemma 5.2 without the fourth moment of the model -/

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


/-- Both conclusions of Lemma 5.2, uniformly for any real cutoff up to
the smaller factor and the sixth root of the product. -/
theorem lemma_5_2 (hw : Windows W Ψ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (p : ℕ) [NeZero p] (B U V : ℝ) (a b : ℤ → ℂ),
      Ranges p X B U V a b →
      let F := convolution p U V a b - auxiliary p X B U V a b W Ψ
      (∀ ξ : ℝ, ‖circle F ξ‖ ≤ X^ε*X/√B) ∧ gowersNorm 2 F ≤ X^ε/B^(1/4:ℝ) := by
  let w := hw.compact.toSchwartzMap hw.smooth
  obtain ⟨A,hc⟩ := hw.toTests.cutoff
  obtain ⟨C,hd⟩ := decay_exists (𝓕 w)
  filter_upwards [eventually_ge_atTop (40000:ℝ),Cube.eventual_setup (show 0 < ε/2 by positivity),
    eventually_rpow_dominates (fee A C) (show ε/2 < ε by linarith)] with
    X hx hs hh p _ B U V a b h
  have hp := hs U V p h.prod.symm (h.size.trans h.short) h.order h.lo h.hi
  have hr := h.setup hx (w₀ := w) hw.toTests.window hw.flat hc hw.plateau hd
  have := h.size
  have hf := fee_one hc.positive hd.positive
  have hl := (hf.2.trans (le_mul_of_one_le_right
    (zero_le_one.trans (hf.1.trans hf.2)) hp.b.one)).trans hh
  exact ⟨fun ξ => (hr.fourier ξ).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (by linarith)) (by positivity)),
    (finite_two hr hp).trans (div_le_div_of_nonneg_right hh (by positivity))⟩

end
end
end Collisions.Arc
