module

public import MixedCube.PrefixNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Partial summation with an independent weight at each sampled frequency -/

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


def envelope (Y : Series ι) (X K ξ : ℝ) :=
  K*‖partialFourier Y ξ ⌊4*X⌋₊‖ +
    ∑ w ∈ sourceBand X, (K/X)*‖partialFourier Y ξ w‖

theorem parts_bound (hs : Source Y X A) (hv : Variation X K P) (ξ : ℝ) :
    ‖weightedInput Y ξ P‖ ≤ envelope Y X K ξ := by
  rw [hs.by_parts,envelope,hs.at_end]
  refine (norm_sub_le ..).trans (add_le_add ?_ (norm_sum_le_of_le _ ?_))
  · rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hv.last (norm_nonneg _)
  · intro w hw
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hv.step _ hw) (norm_nonneg _)

theorem weighted_norm [NeZero p] (hs : Source Y X A)
    (ht : 0 ≤ T) (hk : 0 ≤ K)
    (hc : ∀ w, two univ (fun x : ZMod p => ‖partialFourier Y (frac x) w‖) ≤ p*T)
    (hv : ∀ x : ZMod p, ∃ P : ℕ → ℂ, Variation X K P ∧ F x = weightedInput Y (frac x) P) :
    two univ (fun x => ‖F x‖) ≤ 5*K*(p*T) := by
  have hx := zero_lt_one.trans_le hs.positive
  refine le_trans (two_mono (fun _ _ => norm_nonneg _)
    (g := fun x => envelope Y X K (frac x)) (fun x _ => ?_)) ?_
  · obtain ⟨P,hP,hF⟩ := hv x
    rw [hF]
    exact parts_bound hs hP _
  unfold envelope
  refine (two_add ..).trans ?_
  rw [two_const hk]
  have hw : ((sourceBand X).card:ℝ) ≤ 4*X := by
    rw [sourceBand,Nat.card_Ioc]
    exact (Nat.cast_le.mpr (Nat.sub_le ..)).trans (Nat.floor_le (by positivity))
  refine le_trans (b := K*(p*T)+∑ _w ∈ sourceBand X, K/X*(p*T))
    (add_le_add (mul_le_mul_of_nonneg_left (hc _) hk)
    (le_trans (two_sum univ (sourceBand X)
      (fun w (x : ZMod p) => (K/X)*‖partialFourier Y (frac x) w‖)) ?_)) ?_
  · refine sum_le_sum fun w _ => ?_
    rw [two_const (by positivity)]
    exact mul_le_mul_of_nonneg_left (hc w) (by positivity)
  rw [sum_const,nsmul_eq_mul]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ K/X*(p*T)))).trans_eq
    (by field_simp;ring)

end
end
end Collisions.Arc
