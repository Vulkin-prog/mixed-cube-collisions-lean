module

public import MixedCube.AuxiliaryFourier
public import MixedCube.CountingTwo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A square-summable envelope for every distant response -/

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


theorem radius_away (hb : 1 ≤ B) (hf : ¬ Near θ (arcRadius ⌊B⌋₊)) :
    1 ≤ B^2*‖additive θ - 1‖ := by
  have hr := Nat.floor_pos.mpr hb
  have he := chord hf
  exact (div_le_iff₀ (by positivity)).mp he |>.trans
    (by rw [mul_comm];gcongr;exact Nat.floor_le (zero_le_one.trans hb))

theorem spike_cover [NeZero p] (hB : 1 ≤ B) (hs : ¬ Near (frac x-ξ) (arcRadius ⌊B⌋₊)) :
    1 ≤ 2*B^2 * Peaks.kernel (p/B^2) ξ x * ‖additive (frac x-ξ)-1‖ := by
  have hp := NeZero.pos p
  have hb := zero_lt_one.trans_le hB
  have hn := radius_away hB hs
  have hc : 4*distZ (frac x-ξ) ≤ ‖additive (frac x-ξ)-1‖ := FreeNumerator.chord _
  have hh : 0 ≤ distZ (frac x-ξ) := by unfold distZ;positivity
  have hl := mul_le_mul_of_nonneg_left hc (sq_nonneg B)
  have he : Peaks.kernel (p/B^2) ξ x = 1/(1+B^2*distZ (frac x-ξ)) := by
    unfold Peaks.kernel
    field_simp
  rw [he]
  field_simp
  linarith

variable (h : Region p X B U V A C a b w₀ Ψ)
include h


theorem Region.spike [NeZero p] (hs : s ∈ far ⌊B⌋₊ (frac x)) :
    ‖term (𝓕 w₀) Ψ X B (input U V a b) (frac x) s‖ ≤
      (7200000*A*C*B^4*(1/(s.1:ℝ)^2))*Peaks.kernel (p/B^2) (rationalPoint s) x := by
  obtain ⟨hl,hr⟩ := mem_filter.mp hs
  have ht := h.widths _ (mem_fractions.mp hl).1
  have hk : 0 < s.1 := (mem_Icc.mp (mem_fractions.mp hl).1).1
  have hx := ht.xpos
  have ha := ht.bpos
  have hc := ht.cpos
  have hb := zero_lt_one.trans_le h.pos
  have hh := spike_cover h.pos hr
  have hu : 1 ≤ (p:ℝ)/B^2 := (one_le_div (by positivity)).mpr
    ((pow_le_pow_right₀ h.pos (by decide : 2 ≤ 6)).trans
      (h.sixth.trans (by linarith [h.data.large])))
  have he := Peaks.kernel_nonneg hu (rationalPoint s) x
  let L := 2*B^2*Peaks.kernel (p/B^2) (rationalPoint s) x
  have hn : 0 ≤ L := by unfold L;positivity
  refine (Source.estimate h.data.source (P :=
    response (𝓕 w₀) Ψ X (length B s.1) (frac x-rationalPoint s)) (frac x)
      (by positivity : 0 ≤ 90*A*C*(length B s.1)^2/X*L)
      (fun i hi => ?_)).trans_eq (by unfold L length;field_simp;ring)
  obtain ⟨hk₁,hk₂⟩ := (mem_sourceBand hx.le).mp hi
  refine le_trans (le_mul_of_one_le_right (norm_nonneg _) hh) ?_
  rw [mul_comm L,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ht.transverse_sum hk₁.le hk₂ _) hn

end
end
end Collisions.Arc
