module

public import MixedCube.VariableTransform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Orbit bound at the unique captured denominator -/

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

structure Region (p : ℕ) (X B U V A C : ℝ) (a b : ℤ → ℂ) (w₀ : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℂ) :
    Prop where
  data : Data p ⌊B⌋₊ X U V 1 a b
  order : U ≤ V
  size : B ≤ U
  pos : 1 ≤ B
  room : 200*B ≤ X
  sixth : B^6 ≤ X
  window : WindowTest w₀
  flat : plateau w₀
  widths : band B X A C w₀ Ψ
  left : 1 ≤ A
  right : 1 ≤ C

variable (h : Region p X B U V A C a b w₀ Ψ)
include h


theorem Region.cube : 4*B^3 ≤ X := by
  by_cases hh : B^3 ≤ 4
  · linarith [h.pos,h.room]
  nlinarith [h.sixth]

theorem Region.major (hs : s ∈ fractions ⌊B⌋₊) (hc : captured X B ξ s) :
    ‖transformInput (input U V a b) ξ - term (𝓕 w₀) Ψ X B (input U V a b) ξ s‖ ≤
      constantCost (25*A*C)*X/√B := by
  have ha := h.left
  have hb := zero_lt_one.trans_le h.pos
  have hC := h.right
  have hx := zero_lt_one.trans_le h.data.one
  have ht := h.widths _ (mem_fractions.mp hs).1
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_fractions.mp hs).1
  have h₁ : (1:ℝ) ≤ s.1 := by exact_mod_cast hl
  have hd := zero_lt_one.trans_le h₁
  have hm := (Nat.le_floor_iff hb.le).mp hu
  have hT : 2*length B s.1 ≤ X := by
    rw [length,← mul_div_assoc,div_le_iff₀ hd]
    linarith [h.room,le_mul_of_one_le_right hx.le h₁]
  have hθ : Near (ξ-rationalPoint s) (length B s.1/(100*X)) := by
    rw [length,show 100*B/s.1/(100*X) = B/(s.1*X) by field_simp]
    exact hc
  let P' (i : ℕ) := response (𝓕 w₀) Ψ X (length B s.1) (ξ-rationalPoint s) i - 1
  have hw : ∀ i ∈ sourceBand X, ‖P' i‖ ≤ 25*A*C*s.1/B := by
    intro i hi
    refine (major_error ht h.window h.flat hT hθ hi).trans ?_
    unfold length
    field_simp
    norm_num
  have he := orbit_bound h.data h.order (hc.avoid h.pos h.cube hs) hd
    (hm.trans h.size) (error_variation ht _) hm hw
  rw [norm_sub_rev]
  simp only [term,responseAt,weightedInput,transformInput]
  simpa only [weightedInput,P',mul_sub,mul_one,sum_sub_distrib] using he

end
end
end Collisions.Arc
