module

public import MixedCube.LowAtom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Integrating the short spectrum in each fixed conductor -/

namespace Collisions.Mass
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter MeasureTheory Separate Peaks Shifts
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

variable [NeZero p]
variable (h : Arc.Ranges p X B U V a b) (hC : Costs p X B C D W Ψ)
    (hS : ∀ t : ℝ, Sample X D ((1+|t|)/X) 1 (archTerm p X Ψ t))
include h hC hS

theorem slice_cost (hr : 0 < r) (hd : 0 < d) (Z : ℝ) :
    Separate.cost (component p (input U V a b) X (100*Z) W Ψ (keep Z r d) r d) ≤
      D^2 * √Z * (r:ℝ)⁻¹ * massAt (input U V a b) W (100*Z) (100*Z) r d := by
  let K := D^2 * (√Z/√(r:ℝ))
  have he (f : Frequency) (hf : f ∈ group d) :
      Mixture {H | Separate.cost H ≤ K}
        (amount (100*Z) (weight (input U V a b) W (100*Z) (r,f)))
        (fun z => ∫ t in keep Z r d,
          weight (input U V a b) W (100*Z) (r,f) t * atom p X Ψ (r,f) t z) := by
    have hh := scale_integral (E := {H | Separate.cost H ≤ K})
      (weight_cont hC.tests.smooth.continuous (input U V a b) (100*Z) (r,f))
      (atom_cont (p := p) X Ψ (r,f)) (measurable_keep Z r d)
      (safe_keep safe_constant hr hd) zero_lt_one
    simp only [Complex.ofReal_one,inv_one,one_mul] at hh
    exact hh fun t ht => low_atom h hC (hS t) hr hd hf ht
  have hh := cost_mixture (by unfold K; positivity : 0 ≤ K) (mixture_sum (group d)
    _ _ he le_rfl)
  refine hh.trans_eq ?_
  unfold K massAt
  have hr' : (r:ℝ) = √(r:ℝ)^2 := (Real.sq_sqrt (by positivity)).symm
  conv_rhs => rw [hr',Real.sqrt_sq (Real.sqrt_nonneg _)]
  field_simp

theorem row_cost (hz : 1 ≤ Z) (hb : Z ≤ B) (hu : Z^3 ≤ U) (hr : r ∈ Icc 1 ⌊Z⌋₊) :
    Separate.cost (fun x => ∑ d ∈ Icc 1 ⌊Z/r⌋₊,
      component p (input U V a b) X (100*Z) W Ψ (keep Z r d) r d x) ≤
      D^7 * √Z * (r:ℝ)⁻¹ := by
  have he := (small_mass h hz hu hr hC.tests.smooth.continuous hC.sup
    (divisor_mono hC.div (Nat.floor_mono hb)) (fun _ => 100*Z)).trans hC.pay
  refine (cost_sum _ (fun d => component p (input U V a b) X (100*Z) W Ψ
    (keep Z r d) r d)).trans ((sum_le_sum fun d hd =>
      slice_cost h hC hS (mem_Icc.mp hr).1 (mem_Icc.mp hd).1 Z).trans ?_)
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ D^2 * √Z * (r:ℝ)⁻¹)).trans_eq (by ring)

end
end
end Collisions.Mass
