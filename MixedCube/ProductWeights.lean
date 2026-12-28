module

public import MixedCube.TraceRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Moving the weight along one factor of the product -/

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


def sliding (U ξ : ℝ) (a : ℤ → ℂ) (P : ℕ → ℂ) (n j : ℕ) :=
  FourierModel.inner (slab U) (fun i => a i*P (i*n)) (-ξ) j

theorem weighted_trace_eq (hu : 0 ≤ U) (hv : 0 ≤ V) (ξ : ℝ)
    (a b : ℤ → ℂ) (P : ℕ → ℂ) :
    weightedInput (input U V a b) ξ P =
      ∑ j ∈ slab V, b j * sliding U ξ a P j j := by
  simp only [weightedInput,input,sum_product,dyad_sum_nat hu,dyad_sum_nat hv,
    Int.toNat_natCast,sliding,FourierModel.inner,Nat.cast_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [← mul_assoc (-ξ)];ring

theorem product_input (hu : 1 ≤ U) (hv : 1 ≤ V) (hi : i ∈ slab U)
    (hj : j ∈ slab V) : i*j ∈ sourceBand (U*V) := by
  simpa only [Int.toNat_natCast] using position_range (i := (i,j)) hu hv
    (mem_product.mpr ⟨(nat_dyad (zero_le_one.trans hu)).mpr hi,
      (nat_dyad (zero_le_one.trans hv)).mpr hj⟩)

theorem product_step (hu : 1 ≤ U) (hv : 1 ≤ V) (hi : i ∈ slab U)
    (hj : j ∈ changes V) (h : Variation (U*V) K P) :
    ‖P (i*(j+1))-P (i*j)‖ ≤ 2*K/V := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hj
  have hp := zero_lt_one.trans_le hu
  have hq := zero_lt_one.trans_le hv
  have hc := h.positive
  refine (Variation.span h (product_input hu hv hi ha) (product_input hu hv hi hb)
    (by rw [Nat.mul_succ];omega)).trans ?_
  rw [Nat.mul_succ,Nat.add_sub_cancel_left]
  exact (mul_le_mul_of_nonneg_right ((mem_slab hp.le).mp hi).2
    (by positivity : 0 ≤ K/(U*V))).trans_eq (by field_simp)

theorem sliding_sub (U ξ : ℝ) (a : ℤ → ℂ) (P : ℕ → ℂ) (n j : ℕ) :
    sliding U ξ a P (n+1) j - sliding U ξ a P n j =
      FourierModel.inner (slab U) (fun i => a i * (P (i*(n+1))-P (i*n))) (-ξ) j := by
  simp only [sliding,FourierModel.inner,mul_sub,sub_mul,sum_sub_distrib]

end
end
end Collisions.Arc
