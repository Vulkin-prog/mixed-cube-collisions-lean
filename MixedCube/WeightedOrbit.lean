module

public import MixedCube.ProductWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A square-root gain from a uniformly small product weight -/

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


theorem sampled_bound (h : Data p R X U V 1 a b) (ho : U ≤ V) (hh : Avoid X D ξ)
    (hd : 0 < D) (hu : D ≤ U) (hv : Variation X K P) (ha : 0 ≤ A)
    (hs : ∀ i ∈ sourceBand X, ‖P i‖ ≤ A) :
    ‖weightedInput (input U V a b) ξ P‖^2 ≤
      2*V*(rowCost U V D*A^2+2*V*(2*rowCost U V D*A*(2*K/V))) := by
  obtain rfl := h.product
  have hp := zero_lt_one.trans_le h.one_left
  have hq := zero_lt_one.trans_le h.one_right
  have hk := hv.positive
  have hc : 0 ≤ rowCost U V D := by unfold rowCost;positivity
  rw [weighted_trace_eq hp.le hq.le]
  refine weighted_trace h.one_right hc ha (by positivity)
    (fun j hj => h.second _ ((nat_dyad hq.le).mpr hj)) ?_ ?_
  · intro j hj
    refine hh.neg.row hd hu ho h.one_right (c := fun i => a i*P (i*j)) (fun i hi => ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h.first _ ((nat_dyad hp.le).mpr hi))).trans
      (hs _ (product_input h.one_left h.one_right hi hj))
  · intro j hj
    simp_rw [sliding_sub]
    refine hh.neg.row hd hu ho h.one_right (fun i hi => ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h.first _ ((nat_dyad hp.le).mpr hi))).trans
      (product_step h.one_left h.one_right hi hj hv)

def constantCost (K : ℝ) := 20*Real.exp (2*π)*K

theorem orbit_bound (h : Data p R X U V 1 a b) (ho : U ≤ V) (hh : Avoid X D ξ)
    (hd : 0 < D) (hu : D ≤ U) (hv : Variation X K P) (hB : D ≤ B)
    (hs : ∀ i ∈ sourceBand X, ‖P i‖ ≤ K*D/B) :
    ‖weightedInput (input U V a b) ξ P‖ ≤ constantCost K*X/√B := by
  have hk := hv.positive
  have hb := hd.trans_le hB
  have hp := zero_lt_one.trans_le h.one_left
  have hq := zero_lt_one.trans_le h.one_right
  have hx := zero_lt_one.trans_le h.one
  apply le_of_sq_le_sq _ (by unfold constantCost;positivity)
  refine (sampled_bound h ho hh hd hu hv (by positivity) hs).trans ?_
  rw [div_pow _ (√B),Real.sq_sqrt hb.le,← h.product]
  unfold rowCost constantCost
  calc
    _ = 40*Real.exp (2*π)^2*K^2*(U*V)^2/B*(D/B+8) := by field_simp;ring
    _ ≤ 40*Real.exp (2*π)^2*K^2*(U*V)^2/B*10 :=
      mul_le_mul_of_nonneg_left (by linarith [(div_le_one hb).mpr hB]) (by positivity)
    _ = _ := by ring

end
end
end Collisions.Arc
