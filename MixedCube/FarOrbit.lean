module

public import MixedCube.MinorOrbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Summing the off-centre responses with the denominator factor retained -/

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


def far (R : ℕ) (ξ : ℝ) :=
  (fractions R).filter fun s => ¬ Near (ξ-rationalPoint s) (arcRadius R)

theorem weight_sum (R : ℕ) :
    ∑ s ∈ fractions R, (1:ℝ)/(s.1:ℝ)^2 ≤ R := by
  rw [fractions,sum_sigma]
  calc
    _ ≤ ∑ _ ∈ Icc 1 R, (1:ℝ) := by
      refine sum_le_sum fun k hk => ?_
      simp only [sum_const,nsmul_eq_mul]
      have hp : (1:ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
      rw [mul_one_div,div_le_one (by positivity)]
      exact (Nat.cast_le.mpr (FreeNumerator.unit_card k)).trans (by nlinarith)
    _ = _ := by simp [Nat.card_Icc]

variable (h : Region p X B U V A C a b w₀ Ψ)
include h


theorem Region.far_one (hs : s ∈ far ⌊B⌋₊ ξ) :
    ‖term (𝓕 w₀) Ψ X B (input U V a b) ξ s‖ ≤
      (3600000*A*C*B^4)*(1/(s.1:ℝ)^2) := by
  obtain ⟨hl,hr⟩ := mem_filter.mp hs
  have ht := h.widths _ (mem_fractions.mp hl).1
  have hk : 0 < s.1 := (mem_Icc.mp (mem_fractions.mp hl).1).1
  have hx := ht.xpos
  have ha := ht.bpos
  have hc := ht.cpos
  have hb := zero_lt_one.trans_le h.pos
  have hf := Nat.floor_le hb.le
  let Q := 90*A*C*(length B s.1)^2/X * (⌊B⌋₊:ℝ)^2
  have hh : 0 ≤ Q := by unfold Q;positivity
  refine (Source.estimate h.data.source (P :=
    response (𝓕 w₀) Ψ X (length B s.1) (ξ-rationalPoint s)) ξ hh
    (fun i hi => ht.distant (Nat.floor_pos.mpr h.pos) hr hi)).trans ?_
  unfold Q length
  calc
    _ ≤ 4*1^2*X*(90*A*C*(100*B/s.1)^2/X*B^2) := by gcongr
    _ = _ := by field_simp;ring

theorem Region.far_sum (ξ : ℝ) :
    ‖∑ s ∈ far ⌊B⌋₊ ξ, term (𝓕 w₀) Ψ X B (input U V a b) ξ s‖ ≤ 3600000*A*C*X/√B := by
  have hb := zero_lt_one.trans_le h.pos
  have ha := h.left
  have hc := h.right
  refine (norm_sum_le_of_le _ (fun _ hs => h.far_one hs)).trans ?_
  rw [← mul_sum]
  have hw := (sum_le_sum_of_subset_of_nonneg
    (show far ⌊B⌋₊ ξ ⊆ fractions ⌊B⌋₊ from filter_subset ..)
    (fun s _ _ => by positivity : ∀ s ∈ fractions ⌊B⌋₊, s ∉ far ⌊B⌋₊ ξ → 0 ≤ 1/(s.1:ℝ)^2)).trans
      ((weight_sum _).trans (Nat.floor_le hb.le))
  rw [le_div_iff₀ (by positivity)]
  have he : √B ≤ B := by
    apply le_of_sq_le_sq _ hb.le
    rw [Real.sq_sqrt hb.le]
    nlinarith [h.pos]
  calc
    _ ≤ 3600000*A*C*B^4*B*B := by gcongr
    _ = 3600000*A*C*B^6 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h.sixth (by positivity)

end
end
end Collisions.Arc
