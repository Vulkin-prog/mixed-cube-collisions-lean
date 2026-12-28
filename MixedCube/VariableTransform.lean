module

public import MixedCube.VariableModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The transform of the auxiliary model at arbitrary real frequency -/

namespace Collisions.Arc
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model FourierModel Filter MeasureTheory
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate FourierTransform SchwartzMap Topology

variable {p R q d l r i j g k w z : ℕ} {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n h : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ} {s : RationalPoint}
    {Y : Series ι} {P : ℕ → ℂ} {t u v y : ℝ} {w₀ g₀ : 𝓢(ℝ, ℂ)}


theorem model_circle [NeZero p] (hw : WindowTest w₀) (h : band B X A C w₀ Ψ)
    (hp : 4000*X ≤ p) (Y : Series ι) (ξ : ℝ) :
    circle (fun z : ZMod p => model Y ⌊B⌋₊ X (length B) w₀ Ψ z.val) ξ =
      ∑ s ∈ fractions ⌊B⌋₊, term (𝓕 w₀) Ψ X B Y ξ s := by
  rw [circle,FreeNumerator.sum_val p
    (fun n => model Y ⌊B⌋₊ X (length B) w₀ Ψ n * additive (-ξ*n))]
  simp only [model,weighted_ramanujan,term,responseAt,weightedInput,mul_sum,sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  have h₀ := h _ (mem_fractions.mp hs).1
  rw [response_eq_range h₀ hp,mul_sum]
  exact sum_congr rfl fun n _ => by
    rw [← mul_assoc (Y.amount i / _)]
    exact atom_phase hw h₀.tpos X ξ (rationalPoint s) Ψ (Y.amount i) n (Y.place i)

theorem model_error [NeZero p] (hw : WindowTest w₀) (h : band B X A C w₀ Ψ)
    (hd : Data p R X U V 1 a b) (ξ : ℝ) :
    circle (convolution p U V a b-auxiliary p X B U V a b w₀ Ψ) ξ =
      transformInput (input U V a b) ξ -
        ∑ s ∈ fractions ⌊B⌋₊, term (𝓕 w₀) Ψ X B (input U V a b) ξ s := by
  rw [circle_sub,circle_input (zero_lt_one.trans_le hd.one_left)
    (zero_lt_one.trans_le hd.one_right) (by linarith [hd.large,hd.one,hd.product])]
  exact congrArg (_ - ·) (model_circle hw h hd.large _ ξ)

end
end
end Collisions.Arc
