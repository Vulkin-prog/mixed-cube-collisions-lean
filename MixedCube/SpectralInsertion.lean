module

public import MixedCube.ShortBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A bound for the mixed insertion by the Fourier algebra norm -/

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

def majorant (G : ZMod p → ℂ) (ξ : ZMod p) :=
  ∑ y, ‖ft G y‖ * ‖ft G (y-ξ)‖

theorem majorant_covers (G : ZMod p → ℂ) : Covers G (majorant G) := by
  intro z ξ
  rw [ft_horizontal]
  refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun y _ => ?_)
  rw [norm_mul,norm_mul,wave_norm,norm_star,mul_one]

theorem majorant_fee (G : ZMod p → ℂ) : Insertion.bill (majorant G) ≤ Separate.cost G ^ 4 := by
  refine (sum_sq_le_sq_sum_of_nonneg (fun ξ _ =>
    show 0 ≤ majorant G ξ from sum_nonneg fun _ _ => by positivity)).trans_eq ?_
  have he (y : ZMod p) : ∑ ξ, ‖ft G (y-ξ)‖ = Separate.cost G := by
    exact Fintype.sum_equiv (Equiv.subLeft y) _ _ fun _ => rfl
  unfold majorant
  rw [sum_comm]
  simp_rw [← mul_sum,he,← sum_mul]
  unfold Separate.cost
  ring

theorem additive_insert (G F : ZMod p → ℂ) :
    ‖insertAt 3 G F‖ ≤ Separate.cost G * gowersNorm 2 F * gowersNorm 3 F^6 := by
  have hc : 0 ≤ Separate.cost G := sum_nonneg fun _ _ => norm_nonneg _
  have hn := gowersNorm_nonneg 1 F
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  refine (envelope_bound (majorant_covers G) F).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (majorant_fee G)
    (by positivity)) (by positivity)).trans_eq (by ring)

end
end
end Collisions.ModelBound
