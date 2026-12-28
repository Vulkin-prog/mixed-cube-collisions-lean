module

public import MixedCube.LevelSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Fourth counting moment at one conductor quotient for both tails -/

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


def rawAt (Y : Series ι) (W : ℝ → ℂ) (τ : ℕ → ℝ) (r d : ℕ) :=
  massAt Y W (τ (r*d)) (τ (r*d)) r d

def reducedMass (Y : Series ι) (W : ℝ → ℂ) (τ : ℕ → ℝ) (r d : ℕ) :=
  rawAt Y W τ r d / Separate.fee r

theorem rawAt_nn (Y : Series ι) (W : ℝ → ℂ) (τ : ℕ → ℝ) (r d : ℕ) :
    0 ≤ rawAt Y W τ r d := mass_nn ..

theorem reduced_nn (Y : Series ι) (W : ℝ → ℂ) (τ : ℕ → ℝ) (r d : ℕ) :
    0 ≤ reducedMass Y W τ r d :=
  div_nonneg (rawAt_nn ..) (Real.sqrt_nonneg _)

theorem reduced_eq (hr : 0 < r) (Y : Series ι) (W : ℝ → ℂ) (τ : ℕ → ℝ) (d : ℕ) :
    reducedMass Y W τ r d = Separate.fee r *
      ∑ f ∈ group d, amount (τ (r*d)) (weight Y W (τ (r*d)) (r,f)) := by
  have he := zero_lt_one.trans_le (fee_one hr)
  rw [reducedMass,rawAt,massAt,← fee_sq]
  field_simp

structure Admissible (Y : Series ι) (W : ℝ → ℂ) (A B D : ℝ) (τ : ℕ → ℝ) : Prop where
  positive : 1 ≤ A
  outer : A ≤ B
  cap : ∀ k ∈ Icc 1 ⌊A⌋₊, τ k ≤ 100*B
  energy : ∀ r ∈ Icc 1 ⌊A⌋₊, ∑ d ∈ Icc 1 ⌊A/r⌋₊, rawAt Y W τ r d ^ 2 ≤ D^10

theorem large_admissible (h : Arc.Ranges p X B U V a b) (hC : Costs p X B C D W Ψ) :
    Admissible (input U V a b) W B B D (Arc.length B) := by
  refine ⟨h.size,le_rfl,fun k hk => ?_,fun r hr => row_sq h hC hr⟩
  have he : (1:ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
  exact div_le_self (by linarith [h.size]) he

theorem small_admissible (h : Arc.Ranges p X B U V a b) (hC : Costs p X B C D W Ψ)
    (hz : 1 ≤ Z) (hb : Z ≤ B) (hu : Z^3 ≤ U) :
    Admissible (input U V a b) W Z B D (fun _ => 100*Z) := by
  refine ⟨hz,hb,fun _ _ => by linarith,fun r hr => ?_⟩
  have ht := small_mass h hz hu hr hC.tests.smooth.continuous hC.sup
    (divisor_mono hC.div (Nat.floor_mono hb)) (fun _ => 100*Z)
  exact (sum_sq_le_sq_sum_of_nonneg (fun _ _ => mass_nn ..)).trans
    ((pow_le_pow_left₀ (sum_nonneg fun _ _ => mass_nn ..) (ht.trans hC.pay) _).trans_eq (by ring))

end
end
end Collisions.Mass
