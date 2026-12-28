module

public import MixedCube.ArcPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The same row sieve on major and minor arcs -/

namespace Collisions.Arc
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model FourierModel Filter MeasureTheory PrimeVariance PrimeVariance.Height
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate FourierTransform SchwartzMap Topology

variable {p R q d l r i j g k w z : ℕ} {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n h : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ} {s : RationalPoint}
    {Y : Series ι} {P : ℕ → ℂ} {t u v y : ℝ} {w₀ g₀ : 𝓢(ℝ, ℂ)}


theorem Avoid.sieve (h : Avoid (U*V) D ξ) (hd : 0 < D) (hu : D ≤ U)
    (hv : U ≤ V) (hq : 4*V ≤ q) (hi : Block I U) (c : ℕ → ℂ) :
    (∑ j ∈ range q, ‖FourierModel.inner I c ξ j‖^2) ≤
      Real.exp (2*π)^2 * (q * (2*(U/D))) * ∑ i ∈ I, ‖c i‖^2 := by
  have hq' : 0 < q := Nat.cast_pos.mp (by linarith : 0 < (q:ℝ))
  have hu' := hd.trans_le hu
  have hh := cell_sieve (s := I) (β := orbit ξ) hq' (by positivity : 0 ≤ 2*(U/D))
    (fun _ _ => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩)
    (fun j _ => constant_sieve (h.bin hd hu hv hq hi j)) c
  rw [sum_product] at hh
  simp only [Fintype.sum_unique,one_mul] at hh
  refine le_trans (le_of_eq ?_) hh
  refine sum_congr rfl fun j _ => ?_
  change _ = ‖∑ i ∈ I, c i * additive (j*orbit ξ i)‖^2
  simp only [FourierModel.inner,orbit_phase]

def rowCost (U V D : ℝ) := 20*Real.exp (2*π)^2*U^2*V/D

theorem Avoid.row (h : Avoid (U*V) D ξ) (hd : 0 < D) (hu : D ≤ U)
    (hv : U ≤ V) (hv' : 1 ≤ V) (hc : ∀ i ∈ slab U, ‖c i‖ ≤ A) :
    (∑ j ∈ slab V, ‖FourierModel.inner (slab U) c ξ j‖^2) ≤ rowCost U V D * A^2 := by
  have hu' := hd.trans_le hu
  have hvp := zero_lt_one.trans_le hv'
  let q := ⌈4*V⌉₊
  have hq : 4*V ≤ q := Nat.le_ceil _
  have hq' : (q:ℝ) ≤ 5*V := by
    unfold q
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*V)]
  have he : slab V ⊆ range q := by
    intro j hj
    have := ((mem_slab hvp.le).mp hj).2
    exact mem_range.mpr (by exact_mod_cast (show (j:ℝ) < q by linarith))
  refine le_trans (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => sq_nonneg _))
    ((h.sieve hd hu hv hq (slab_block hu'.le) c).trans ?_)
  have ha : (∑ i ∈ slab U, ‖c i‖^2) ≤ 2*U*A^2 := by
    refine le_trans (sum_le_sum (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hc i hi) 2)) ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (slab_size hu'.le) (sq_nonneg _)
  calc
    _ ≤ Real.exp (2*π)^2 * (5*V*(2*(U/D))) * (2*U*A^2) := by gcongr
    _ = _ := by unfold rowCost;ring

end
end
end Collisions.Arc
