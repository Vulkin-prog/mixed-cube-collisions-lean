module

public import MixedCube.TracePoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A subpower pointwise bound on the short model including the zero residue -/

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

omit h in
theorem slice_point (hr : 0 < r) (hd : 0 < d) (Z : ℝ) (x : ZMod p) :
    ‖component p (input U V a b) X (100*Z) W Ψ (keep Z r d) r d x‖ ≤
      D * commonMass r x.val * massAt (input U V a b) W (100*Z) (100*Z) r d := by
  let K := D * commonMass r x.val * √(r:ℝ)
  have he (f : Frequency) (_ : f ∈ group d) :
      Mixture {H | ‖H x‖ ≤ K}
        (amount (100*Z) (weight (input U V a b) W (100*Z) (r,f)))
        (fun z => ∫ t in keep Z r d,
          weight (input U V a b) W (100*Z) (r,f) t * atom p X Ψ (r,f) t z) := by
    have hh := scale_integral (E := {H | ‖H x‖ ≤ K})
      (weight_cont hC.tests.smooth.continuous (input U V a b) (100*Z) (r,f))
      (atom_cont (p := p) X Ψ (r,f)) (measurable_keep Z r d)
      (safe_keep safe_constant hr hd) zero_lt_one
    simp only [Complex.ofReal_one,inv_one,one_mul] at hh
    exact hh fun t _ => atom_point (s := (r,f)) hr (hS t) x
  have hn := common_nn r x.val
  have := hC.pos
  exact (point_mixture x (by unfold K;positivity : 0 ≤ K) (mixture_sum (group d)
    _ _ he le_rfl)).trans_eq (by unfold K massAt;ring)

theorem short_point (hz : 1 ≤ Z) (hb : Z ≤ B) (hu : Z^3 ≤ U) (x : ZMod p) :
    ‖short p X Z U V a b Ψ x‖ ≤ D^8 := by
  have hD := hC.pos
  by_cases hx : x.val = 0
  · have he : Ψ 0 = 0 := not_ne_iff.mp fun hn => by have := (hC.tests.range _ hn).1;norm_num at this
    have ht : short p X Z U V a b Ψ x = 0 := by
      simp [short,synthesis,component,atom,archTerm,hx,he]
    rw [ht,norm_zero]
    positivity
  have hh : harmonicMass ⌊Z⌋₊ ≤ D :=
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono hb))
      (fun r _ _ => by positivity)).trans (harmonic_control h hC)
  rw [← short_eq safe_constant hC.tests.flat (le_refl Z),synthesis]
  calc
    _ ≤ ∑ r ∈ Icc 1 ⌊Z⌋₊, D^6 * commonMass r x.val := by
      refine norm_sum_le_of_le _ fun r hr => ?_
      have he := (small_mass h hz hu hr hC.tests.smooth.continuous hC.sup
        (divisor_mono hC.div (Nat.floor_mono hb)) (fun _ => 100*Z)).trans hC.pay
      refine (norm_sum_le ..).trans ((sum_le_sum fun d hd =>
        slice_point hC hS (mem_Icc.mp hr).1 (mem_Icc.mp hd).1 Z x).trans ?_)
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left he
        (mul_nonneg hD.le (common_nn r x.val))).trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left ((common_weight _ _ (Nat.pos_of_ne_zero hx)).trans
        (mul_le_mul (hC.residue x) hh (harmonic_nn _) hD.le))
        (by positivity : 0 ≤ D^6)).trans_eq (by ring)

end
end
end Collisions.Mass
