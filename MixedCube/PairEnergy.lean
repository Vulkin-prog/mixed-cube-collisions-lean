module

public import MixedCube.SideEnergies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Cauchy over a set of characters and the common real interval -/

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


def pairNorm (U V : ℝ) (d g : ℕ) (c e : ℕ → ℂ) (P : Finset Frequency) (T : ℝ) :=
  ∑ f ∈ P, amount T (fun t => side U d c f t * side V g e f t)

theorem weighted_pair (U V T K : ℝ) (d g : ℕ) (c e : ℕ → ℂ) (f : Frequency) :
    2*K*gridCost*amount T (fun t => side U d c f t * side V g e f t) ≤
      K^2*single U d c f T + gridCost^2*single V g e f T := by
  have hu := side_continuous U d c f
  have hv := side_continuous V g e f
  have he {F : ℝ → ℂ} (h : Continuous F) (R : ℝ) :
      Integrable (fun t => R*‖F t‖^2) (volume.restrict (Mellin.window T)) :=
    (continuous_const.mul (h.norm.pow 2)).integrableOn_Icc
  change _ ≤ K^2*(∫ t in Mellin.window T, ‖side U d c f t‖^2) +
    gridCost^2*(∫ t in Mellin.window T, ‖side V g e f t‖^2)
  rw [amount,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add (he hu _) (he hv _)]
  refine integral_mono ((hu.mul hv).norm.integrableOn_Icc.const_mul _) ((he hu _).add (he hv _))
    (fun t => ?_)
  rw [norm_mul]
  nlinarith [sq_nonneg (K*‖side U d c f t‖ - gridCost*‖side V g e f t‖)]

theorem pair_square (hp : ∑ f ∈ P, single U d c f T ≤ gridCost)
    (V : ℝ) (g : ℕ) (e : ℕ → ℂ) :
    (pairNorm U V d g c e P T)^2 ≤ gridCost*∑ f ∈ P, single V g e f T := by
  let K := pairNorm U V d g c e P T
  have hh := sum_le_sum (s := P) fun f _ => weighted_pair U V T K d g c e f
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum] at hh
  have he := hh.trans (add_le_add (mul_le_mul_of_nonneg_left hp (sq_nonneg K)) le_rfl)
  change 2*K*gridCost*K ≤ _ at he
  change K^2 ≤ _
  apply le_of_mul_le_mul_left _ grid_pos
  linarith

end
end
end Collisions.Mass
