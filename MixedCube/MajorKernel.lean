module

public import MixedCube.LinearPlateau
public import MixedCube.WeightedOrbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Uniform central error of order one over the Mellin length -/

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


theorem linear_error (b₁ : Parameters X T A C g₀ Ψ) (hy : X ≤ y)
    (hy' : y ≤ 4*X) (θ : ℝ) :
    ‖(∑' h, signal g₀ Ψ X T y θ h) - ∑' h, linear g₀ T y θ h‖ ≤ 20*A*C/T := by
  have ha := b₁.bpos
  have hc := b₁.cpos
  have ht := b₁.tpos
  have hx := b₁.xpos
  rw [← (b₁.signal_sum hy (by linarith) θ).1.tsum_sub (linear_sum g₀ ht (hx.trans_le hy) θ)]
  refine (mesh_cap b₁.rpos b₁.rsmall (show 0 ≤ 5*A/T*C by positivity)
    (F := fun h => signal g₀ Ψ X T y θ h - linear g₀ T y θ h) (fun h => ?_)).2.trans_eq
      (by ring)
  unfold FourierModel.signal linear
  rw [← sub_mul,norm_mul,additive_norm,mul_one]
  exact b₁.linearization hy hy' h

theorem major_error (b₁ : Parameters X T A C (𝓕 w₀) Ψ) (hw : WindowTest w₀)
    (hP : plateau w₀) (hT : 2*T ≤ X) (hθ : Near θ (T/(100*X))) (hi : i ∈ sourceBand X) :
    ‖response (𝓕 w₀) Ψ X T θ i - 1‖ ≤ 20*A*C/T := by
  obtain ⟨hl,hu⟩ := (mem_sourceBand b₁.xpos.le).mp hi
  obtain ⟨k,hk⟩ := hθ
  have ht := b₁.tpos
  have hx := b₁.xpos
  have hh : (i:ℝ)/T * |θ-k| ≤ 1/4 :=
    (mul_le_mul (div_le_div_of_nonneg_right hu ht.le) hk
      (abs_nonneg _) (by positivity)).trans (by field_simp;norm_num)
  rw [signal_period _ _ _ _ _ _ k,← displaced hw hP ht (hT.trans hl.le) hh]
  exact linear_error b₁ hl.le hu _

theorem error_variation (b₁ : Parameters X T A C g₀ Ψ) (θ : ℝ) :
    Variation X (25*A*C) (fun i => response g₀ Ψ X T θ i - 1) := by
  have hu := b₁.variation θ
  have ha := b₁.cutoff.positive
  have hc := b₁.decay.positive
  have hx := b₁.xpos
  have h : 1 ≤ A*C := one_le_mul_of_one_le_of_one_le ha hc
  refine ⟨by positivity,?_,fun i hi => ?_⟩
  · exact (norm_sub_le ..).trans (by rw [norm_one];linarith [hu.last])
  · rw [sub_sub_sub_cancel_right]
    exact (hu.step _ hi).trans (div_le_div_of_nonneg_right (by linarith) hx.le)

end
end
end Collisions.Arc
