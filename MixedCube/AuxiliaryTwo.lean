module

public import MixedCube.NearEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Second uniformity directly from the discrete response -/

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


theorem spectral_two [NeZero p] (hF : ∀ x, ‖ft F x‖ ≤ L)
    (hc : two univ (fun x => ‖ft F x‖) ≤ T) :
    gowersNorm 2 F ^ 4 ≤ L^2*T^2 := by
  rw [gowers_two]
  calc
    _ ≤ ∑ ξ, L^2 * ‖ft F ξ‖^2 := sum_le_sum fun ξ _ =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hF ξ) 2) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum,← two_sq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (two_nn ..) hc 2) (sq_nonneg _)

def fee (A C : ℝ) := price A C + 30000000*A*C

theorem fee_one (ha : 1 ≤ A) (hc : 1 ≤ C) : 1 ≤ price A C ∧ price A C ≤ fee A C :=
  ⟨price_one ha hc,le_add_of_nonneg_right (by positivity)⟩

variable (h : Region p X B U V A C a b w₀ Ψ)
include h


theorem Region.second [NeZero p] (ht : 1 ≤ T) (hl : Peaks.harmonicMass ⌊B⌋₊ ≤ T)
    (hc : ∀ x, ‖convolution p U V a b x‖ ≤ T) :
    two univ (fun x => ‖ft (convolution p U V a b-auxiliary p X B U V a b w₀ Ψ) x‖)
      ≤ fee A C*T := by
  have ha := h.left
  have hC := h.right
  have hp := NeZero.pos p
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hp : (0:ℝ) < p)
  rw [← circle_size]
  refine le_trans (two_mono (fun _ _ => norm_nonneg _)
    (g := fun x => ‖primary (𝓕 w₀) Ψ X B (input U V a b) (frac x)‖ +
      ‖distant (𝓕 w₀) Ψ X B (input U V a b) (frac x)‖) ?_)
    ((two_add ..).trans ((add_le_add (h.near_energy (zero_le_one.trans ht) hc) h.remote).trans ?_))
  · intro x _
    rw [model_error h.window h.widths h.data,primary,distant,closeSet,far]
    refine le_trans (le_of_eq ?_) (norm_sub_le ..)
    rw [sub_sub, sum_filter_add_sum_filter_not]
  have he := price_one ha hC
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ 28800000*A*C*p))) ?_
  unfold fee
  linarith [show 0 ≤ (p:ℝ)*price A C*T by positivity,
    show 0 ≤ A*C*p*T by positivity]

end
end
end Collisions.Arc
