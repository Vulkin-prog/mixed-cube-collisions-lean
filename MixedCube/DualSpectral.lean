module

public import MixedCube.DualRestricted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # A common dual bound for the full and truncated character coefficients -/

namespace Collisions.Mass
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter MeasureTheory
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


def raw (Y : Series ι) (r d : ℕ) (T : ℝ) :=
  ∑ f ∈ group d, amount T (spectral Y (r,f))

theorem raw_nn (Y : Series ι) (r d : ℕ) (T : ℝ) : 0 ≤ raw Y r d T :=
  sum_nonneg fun _ _ => amount_nn ..

theorem raw_split (Y : Series ι) (r d : ℕ) (T : ℝ) :
    raw Y r d T ≤ ∑ w ∈ r.divisors, (w:ℝ)*sliceMass Y w d T := by
  refine (sum_le_sum (s := group d) fun f _ => spectral_norm Y T (r,f)).trans_eq ?_
  simp only [sliceMass,mul_sum]
  rw [sum_comm]

theorem dual_estimate (hu : 0 < U) (hv : 0 < V)
    (ha : ∀ i ∈ dyad U, ‖a i‖ ≤ 1) (hb : ∀ j ∈ dyad V, ‖b j‖ ≤ 1)
    (hl : controlled U r R τ Λ) (hr : controlled V r R τ full)
    (hn : ∀ k ∈ Icc 1 R, 0 ≤ Λ k)
    (hD : DivisorBound r D) (hp : 0 < r) :
    ∑ k ∈ Icc 1 R, Λ k*raw (input U V a b) r k (τ k) ≤ D^2*gridCost := by
  have hc := grid_pos
  have hd := hD r (mem_Icc.mpr ⟨hp,le_rfl⟩)
  have := (Nat.cast_nonneg _).trans hd
  refine le_trans (sum_le_sum fun k hk =>
    mul_le_mul_of_nonneg_left (raw_split _ _ _ _) (hn k hk)) ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine le_trans (sum_le_sum (g := fun _ => D*gridCost) ?_) ?_
  · intro w hw
    have hh := in_divisor_range (mem_Icc.mpr ⟨hp,le_rfl⟩ : r ∈ Icc 1 r) hw
    exact (weighted_slice hu hv ha hb hl hr hn hh).trans (mul_le_mul_of_nonneg_right
      (hD _ hh) hc.le)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ D*gridCost)).trans_eq (by ring)

end
end
end Collisions.Mass
