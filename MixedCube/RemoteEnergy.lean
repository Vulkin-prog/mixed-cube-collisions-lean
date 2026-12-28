module

public import MixedCube.RemoteSpike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The sum of the distant envelopes in the second counting norm -/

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


theorem weight_harmonic (R : ℕ) :
    ∑ s ∈ fractions R, (1:ℝ)/(s.1:ℝ)^2 ≤ Peaks.harmonicMass R := by
  rw [fractions,sum_sigma,Peaks.harmonicMass]
  refine sum_le_sum fun k hk => ?_
  simp only [sum_const,nsmul_eq_mul]
  have hp : 0 < k := (mem_Icc.mp hk).1
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (FreeNumerator.unit_card k))
    (by positivity : 0 ≤ (1:ℝ)/(k:ℝ)^2)).trans_eq (by field_simp)

theorem spike_norm [NeZero p] (hb : 1 ≤ B) (hp : B^6 ≤ p) (ξ : ℝ) :
    B^4*two univ (Peaks.kernel (p/B^2) ξ (p := p)) ≤ 4*p := by
  have hh := zero_lt_one.trans_le hb
  have hn := NeZero.pos p
  have hu : 1 ≤ (p:ℝ)/B^2 := (one_le_div (by positivity)).mpr
    ((pow_le_pow_right₀ hb (by decide : 2 ≤ 6)).trans hp)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,two_sq]
  refine (mul_le_mul_of_nonneg_left (Peaks.kernel_sq hu ξ p) (sq_nonneg _)).trans ?_
  field_simp
  linarith

def distant (g : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℂ) (X B : ℝ) (Y : Series ι) (ξ : ℝ) :=
  ∑ s ∈ far ⌊B⌋₊ ξ, term g Ψ X B Y ξ s

variable (h : Region p X B U V A C a b w₀ Ψ)
include h


theorem Region.remote [NeZero p] :
    two univ (fun x : ZMod p => ‖distant (𝓕 w₀) Ψ X B (input U V a b) (frac x)‖) ≤
      28800000*A*C*p*Peaks.harmonicMass ⌊B⌋₊ := by
  have ha := h.left
  have hc := h.right
  have hb := zero_lt_one.trans_le h.pos
  have hp : B^6 ≤ p := h.sixth.trans (by linarith [h.data.large,h.data.one])
  have hk : 1 ≤ (p:ℝ)/B^2 := (one_le_div (by positivity)).mpr
    ((pow_le_pow_right₀ h.pos (by decide : 2 ≤ 6)).trans hp)
  let f (s : RationalPoint) (x : ZMod p) :=
    (7200000*A*C*B^4*(1/(s.1:ℝ)^2))*Peaks.kernel (p/B^2) (rationalPoint s) x
  refine le_trans (two_mono (fun _ _ => norm_nonneg _)
    (g := fun x => ∑ s ∈ fractions ⌊B⌋₊, f s x) ?_) ((two_sum _ _ f).trans ?_)
  · intro x _
    exact (norm_sum_le_of_le _ (n := fun s => f s x) (fun _ hs => h.spike hs)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun s _ _ =>
        mul_nonneg (by positivity) (Peaks.kernel_nonneg hk _ _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weight_harmonic _) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  unfold f
  rw [two_const (by positivity)]
  have he := spike_norm h.pos hp (rationalPoint s)
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_left he
      (by positivity : 0 ≤ 7200000*A*C*(1/(s.1:ℝ)^2))).trans_eq (by ring))

end
end
end Collisions.Arc
