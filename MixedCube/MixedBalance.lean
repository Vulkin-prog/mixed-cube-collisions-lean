module

public import MixedCube.MixedScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Absorbing three different powers of the residual norm -/

namespace Collisions.ModelBound
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter MeasureTheory Separate Shifts Mass Cube
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance PrimeVariance.LargeSieve PrimeVariance.Height

variable {p R q d l r i j g k w z : ℕ} {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ} {s : Band} {f : Frequency}
    {Y : Series ι} {t u v y : ℝ} {J : ℕ} {P : Finset Frequency}

variable {τ Λ : ℕ → ℝ}

variable {γ σ u ρ : ℝ} [NeZero p] {G₁ G₂ : ZMod p → ℂ}

theorem balance (ht : 0 ≤ T)
    (h : D^8 ≤ T^4*D^4 + (T^2*D^6 + T*D^7)) : D ≤ 2*T := by
  by_contra! hh
  have hp : 0 < D := by linarith
  have ha := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh.le 4)
    (show 0 ≤ D^4 by positivity)
  have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh.le 2)
    (show 0 ≤ D^6 by positivity)
  have hc := mul_le_mul_of_nonneg_right hh.le (show 0 ≤ D^7 by positivity)
  nlinarith only [ha,hb,hc,h,show 0 < D^8 by positivity]

theorem close_cube (ht : 0 ≤ T) (he : F = G-G₁)
    (ha : ‖insertAt 3 G F‖ ≤ T^4*gowersNorm 3 F^4)
    (hb : Separate.cost G₂ * gowersNorm 2 F ≤ T^2)
    (hc : gowersNorm 3 (G₁-G₂) ≤ T) :
    gowersNorm 3 F ≤ 2*T := by
  have hn := gowersNorm_nonneg 2 F
  refine balance ht ((two_insertions F G (G₂+(G₁-G₂))
    (by rw [add_sub_cancel,he])).trans (add_le_add ha ?_))
  rw [insert_add]
  exact (norm_add_le _ _).trans (add_le_add
    ((additive_insert _ _).trans (mul_le_mul_of_nonneg_right hb (pow_nonneg hn 6)))
    ((gowers_insert _ _).trans (mul_le_mul_of_nonneg_right hc (pow_nonneg hn 7))))

theorem transfer (F G H : ZMod p → ℂ) :
    gowersNorm 3 (F-H) ≤ gowersNorm 3 (F-G) + gowersNorm 3 (G-H) := by
  have he := gowersNorm_add 2 (F-G) (G-H)
  change gowersNorm 3 (F-G+(G-H)) ≤ _ at he
  rwa [sub_add_sub_cancel] at he

theorem upper_pair (h : gowersNorm 3 (F-G) ≤ T)
    (ht : gowersNorm 3 (G-G₁) + gowersNorm 3 (G-G₂) ≤ A) :
    gowersNorm 3 (F-G₁) ≤ T+A ∧ gowersNorm 3 (F-G₂) ≤ T+A := by
  have hp : 0 ≤ gowersNorm 3 (G-G₁) := gowersNorm_nonneg 2 _
  have hq : 0 ≤ gowersNorm 3 (G-G₂) := gowersNorm_nonneg 2 _
  exact ⟨(transfer F G G₁).trans (add_le_add h (by linarith)),
    (transfer F G G₂).trans (add_le_add h (by linarith))⟩

end
end
end Collisions.ModelBound
