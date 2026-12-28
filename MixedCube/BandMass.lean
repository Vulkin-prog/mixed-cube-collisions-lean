module

public import MixedCube.BandWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # The three integral estimates of Lemma 5.1 -/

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


def bill (K D : ℝ) := K*D^3*gridCost

theorem divisor_mono (hd : DivisorBound R D) (hr : r ≤ R) : DivisorBound r D := by
  intro i hi
  exact hd i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans hr⟩)

theorem divisor_level (hd : DivisorBound ⌊B⌋₊ D) (hr : 0 < r) (hk : k ∈ Icc 1 ⌊B/r⌋₊) :
    ((r*k).divisors.card:ℝ) ≤ D := hd _ (mem_Icc.mpr
      ⟨Nat.mul_pos hr (mem_Icc.mp hk).1,(factor_floor hr).mpr (mem_Icc.mp hk).2⟩)

theorem large_mass (h : Arc.Ranges p X B U V a b) (hh : r ∈ Icc 1 ⌊B⌋₊)
    (hw : Continuous W) (hK : ∀ t, ‖W t‖ ≤ K) (hD : DivisorBound ⌊B⌋₊ D) :
    two (Icc 1 ⌊B/r⌋₊) (fun d =>
      massAt (input U V a b) W (largeTime B r d) (largeTime B r d) r d) ≤ bill K D := by
  have hc := (norm_nonneg _).trans (hK 0)
  have he := (Nat.cast_nonneg _).trans (hD r hh)
  have hd := divisor_mono hD (mem_Icc.mp hh).2
  have hr := (mem_Icc.mp hh).1
  refine le_trans (two_mono (fun _ _ => mass_nn ..) (fun d hd' =>
    mass_bound hw hK hr (divisor_level hD hr hd') _ _ _)) ?_
  rw [two_const (by positivity)]
  exact (mul_le_mul_of_nonneg_left (raw_large h hh hd) (by positivity : 0 ≤ K*D)).trans_eq
    (by unfold bill;ring)

theorem small_mass (h : Arc.Ranges p X B U V a b) (hz : 1 ≤ Z) (hu : Z^3 ≤ U)
    (hh : r ∈ Icc 1 ⌊Z⌋₊) (hw : Continuous W) (hK : ∀ t, ‖W t‖ ≤ K)
    (hD : DivisorBound ⌊Z⌋₊ D) (τ : ℕ → ℝ) :
    (∑ d ∈ Icc 1 ⌊Z/r⌋₊, massAt (input U V a b) W (τ d) (100*Z) r d) ≤ bill K D := by
  have hc := (norm_nonneg _).trans (hK 0)
  have he := (Nat.cast_nonneg _).trans (hD r hh)
  have hd := divisor_mono hD (mem_Icc.mp hh).2
  have hr := (mem_Icc.mp hh).1
  refine le_trans (sum_le_sum (fun d hd' =>
    mass_bound hw hK hr (divisor_level hD hr hd') _ _ _)) ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (raw_small h hz hu hh hd)
    (by positivity : 0 ≤ K*D)).trans_eq (by unfold bill;ring)

end
end
end Collisions.Mass
