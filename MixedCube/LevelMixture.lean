module

public import MixedCube.LevelFourth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Control of arbitrary measurable portions by full-window integrals -/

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

variable {E₀ : ℕ → ℕ → Set ℝ} {w₁ : ℕ → ℕ → ℝ}


theorem scale_integral [NeZero p] {E : Set (ZMod p → ℂ)} {b : ℝ → ℂ} {g : ℝ → ZMod p → ℂ}
    {L : Set ℝ} (hb : Continuous b) (hg : ∀ z, Continuous (fun t => g t z))
    (hL : MeasurableSet L) (hs : L ⊆ Mellin.window T) (hA : 0 < A)
    (he : ∀ t ∈ L, (fun z => ((A:ℂ)⁻¹)*g t z) ∈ E) :
    Mixture E (A*amount T b) (fun z => ∫ t in L, b t * g t z) := by
  let c (t : ℝ) := (A:ℂ)*b t
  let f (t : ℝ) (z : ZMod p) := ((A:ℂ)⁻¹) * g t z
  have hc : Continuous c := continuous_const.mul hb
  have hh : Mixture E (∫ t in L, ‖c t‖) (fun z => ∫ t in L, c t * f t z) :=
    mixture_integral (b := c) (f := f) (hc.integrableOn_Icc.mono_set hs)
      (fun z => (hc.mul (continuous_const.mul (hg z))).integrableOn_Icc.mono_set hs)
      ((ae_restrict_mem hL).mono he)
  have heq (t : ℝ) (z : ZMod p) : c t * f t z = b t * g t z := by
    unfold c f
    field_simp
  have hall : (∫ t in L, ‖c t‖) ≤ A*amount T b := by
    refine (setIntegral_mono_set (hc.norm.integrableOn_Icc (a := -T) (b := T))
      (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ => @hs _)).trans_eq ?_
    simp only [c,norm_mul,Complex.norm_real,Real.norm_of_nonneg hA.le,
      integral_const_mul,amount,Mellin.window]
  simp_rw [heq] at hh
  exact fun a B hB h => (hh a B hB h).trans (mul_le_mul_of_nonneg_right hall hB)

theorem tail_sub (τ : ℕ → ℝ) (Z : ℝ) (r d : ℕ) :
    tail Z τ r d ⊆ Mellin.window (τ (r*d)) := Set.sdiff_subset

theorem tail_measurable (τ : ℕ → ℝ) (Z : ℝ) (r d : ℕ) :
    MeasurableSet (tail Z τ r d) := measurableSet_Icc.diff (measurable_keep ..)

variable (h : Arc.Ranges p X B U V a b) (hC : Costs p X B C D W Ψ)
    (hX : 10^26 ≤ X) (hΨ : Cutoff Ψ D)

include h hC hX hΨ

theorem tail_slice [NeZero p] [NeZero q] (hz : 1 ≤ Z)
    (hr : r ∈ Icc 1 ⌊B⌋₊) (hd : d ∈ Icc 1 ⌊B/r⌋₊) (hq : r*d ∣ q)
    (ht : τ (r*d) ≤ 100*B) :
    Mixture (factors X B C 1 (cubeCost p q (D^23/Z)) (r*d))
      (reducedMass (input U V a b) W τ r d)
      (component p (input U V a b) X (τ (r*d)) W Ψ (tail Z τ r d) r d) := by
  rw [reduced_eq (mem_Icc.mp hr).1,mul_sum]
  refine mixture_sum (group d) (fun f z => ∫ t in tail Z τ r d,
    weight (input U V a b) W (τ (r*d)) (r,f) t * atom p X Ψ (r,f) t z)
      _ (fun f hf => ?_) le_rfl
  exact scale_integral (weight_cont hC.tests.smooth.continuous _ _ _)
    (atom_cont _ _ _) (tail_measurable ..) (tail_sub ..)
    (zero_lt_one.trans_le (fee_one (mem_Icc.mp hr).1)) fun t ht' =>
      tail_member h hC hX hΨ hz hr hd hq hf ((mem_time.mp ht'.1).trans ht) ht'.2

end
end
end Collisions.Mass
