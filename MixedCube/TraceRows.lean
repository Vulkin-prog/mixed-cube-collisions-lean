module

public import MixedCube.TraceBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Interpolation between amplitude and first variation of the response -/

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

variable {u₀ : ℕ → ℕ → ℂ} {f g : ℕ → ℂ}


theorem trace_energy (hv : 1 ≤ V) (hc : 0 ≤ C) (ha : 0 ≤ A) (hh : 0 ≤ H)
    (hu : ∀ i ∈ slab V, ∑ j ∈ slab V, ‖u₀ i j‖^2 ≤ C*A^2)
    (hd : ∀ i ∈ changes V, ∑ j ∈ slab V, ‖u₀ (i+1) j - u₀ i j‖^2 ≤ C*H^2) :
    (∑ j ∈ slab V, ‖u₀ j j‖^2) ≤ C*A^2+2*V*(2*C*A*H) := by
  refine le_trans (sum_le_sum (fun j hj => trace_slab V (fun i => ‖u₀ i j‖^2) hj)) ?_
  rw [sum_add_distrib,sum_comm (s := slab V) (t := changes V)]
  refine add_le_add (hu _ (top_slab hv)) (le_trans (sum_le_sum (fun i hi =>
    square_change hc ha hh (hu _ (mem_filter.mp hi).1) (hu _ (mem_filter.mp hi).2) (hd i hi))) ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_filter_le _ _)).trans
    (slab_size (zero_le_one.trans hv))) (by positivity)

theorem weighted_trace (hv : 1 ≤ V) (hc : 0 ≤ C) (ha : 0 ≤ A) (hh : 0 ≤ H)
    (hb : ∀ j ∈ slab V, ‖b j‖ ≤ 1)
    (hu : ∀ i ∈ slab V, ∑ j ∈ slab V, ‖u₀ i j‖^2 ≤ C*A^2)
    (hd : ∀ i ∈ changes V, ∑ j ∈ slab V, ‖u₀ (i+1) j - u₀ i j‖^2 ≤ C*H^2) :
    ‖∑ j ∈ slab V, b j*u₀ j j‖^2 ≤ 2*V*(C*A^2+2*V*(2*C*A*H)) := by
  refine (PrimeVariance.cauchy_sum (slab V) (fun j => b j) (fun j => u₀ j j)).trans
    (mul_le_mul ?_ (trace_energy hv hc ha hh hu hd) (by exact sum_nonneg fun _ _ => sq_nonneg _)
      (by linarith))
  refine le_trans (sum_le_sum (fun j hj => pow_le_one₀ (norm_nonneg _) (hb j hj))) ?_
  simpa using slab_size (zero_le_one.trans hv)

theorem Variation.span (h : Variation X D P) (hi : i ∈ sourceBand X) (hj : j ∈ sourceBand X)
    (he : i ≤ j) : ‖P j-P i‖ ≤ ((j-i:ℕ):ℝ)*(D/X) := by
  rw [← sum_Ico_sub P he]
  have hl : Ico i j ⊆ sourceBand X := by
    intro k hk
    simp only [sourceBand,mem_Ioc,mem_Ico] at *
    omega
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun k hk => h.step _ (hl hk))).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico]

end
end
end Collisions.Arc
