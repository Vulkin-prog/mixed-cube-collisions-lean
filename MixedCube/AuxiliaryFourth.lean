module

public import MixedCube.ConvexAssembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # A uniform bound for the fourth moment of the full auxiliary model -/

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

variable (h : Arc.Ranges p X B U V a b) (hC : Costs p X B C D W Ψ)

include h hC

theorem weighted_row [NeZero p] (hr : r ∈ Icc 1 ⌊B⌋₊) :
    (∑ l ∈ r.divisors, (l:ℝ)/r * 𝔼 x,
      ‖rowPart p (input U V a b) X B W Ψ r l x‖^4) ≤ D^58 * (r:ℝ)⁻¹ := by
  have hp := (mem_Icc.mp hr).1
  have hd := hC.pos
  refine (sum_le_sum (g := fun _ => D^57*(r:ℝ)⁻¹) fun l hl => ?_).trans ?_
  · have hl' := Nat.pos_of_mem_divisors hl
    exact (mul_le_mul_of_nonneg_left (row_fourth h hC hr hl)
      (by positivity : 0 ≤ (l:ℝ)/r)).trans_eq (by field_simp)
  rw [sum_const,nsmul_eq_mul,← mul_assoc,pow_succ' D 57]
  gcongr
  exact hC.div r hr

theorem main_fourth [NeZero p] :
    (𝔼 x, ‖Arc.auxiliary p X B U V a b W Ψ x‖^4) ≤ D^65 := by
  have hp := hC.pos
  refine (expect_le_expect fun x _ => weighted_aux h hC x).trans ?_
  simp only [← mul_expect,expect_sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun r hr => weighted_row h hC hr))
    (by positivity : 0 ≤ (D^2)^3)).trans ?_
  rw [← mul_sum,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (harmonic_control h hC)
    (by positivity : 0 ≤ (D^2)^3 * D^58)).trans_eq (by ring)

end
end
end Collisions.Mass
