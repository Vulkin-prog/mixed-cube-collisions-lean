module

public import MixedCube.ProgressionEntry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Decomposition of the auxiliary model with the arithmetic weights l over r -/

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


theorem entry_cont (hw : Continuous W) (Y : Series ι) (X T : ℝ) (Ψ : ℝ → ℂ)
    (r l : ℕ) (f : Frequency) (x : ZMod p) :
    Continuous (fun t => (weight Y W T (r,f) t * entry l (r,f)) * maskedTerm p X Ψ l f t x) :=
  ((weight_cont hw _ _ _).mul continuous_const).mul (masked_cont ..)

theorem part_one (hr : 0 < r) (hw : Continuous W) (Y : Series ι) (X T : ℝ)
    (Ψ : ℝ → ℂ) (f : Frequency) (x : ZMod p) :
    (∫ t in Mellin.window T, weight Y W T (r,f) t * atom p X Ψ (r,f) t x) =
    ∑ l ∈ r.divisors, ((l:ℂ)/r) * ∫ t in Mellin.window T,
      (weight Y W T (r,f) t * entry l (r,f)) * maskedTerm p X Ψ l f t x := by
  have he (t : ℝ) : weight Y W T (r,f) t * atom p X Ψ (r,f) t x =
      ∑ l ∈ r.divisors, ((l:ℂ)/r) *
        ((weight Y W T (r,f) t * entry l (r,f)) * maskedTerm p X Ψ l f t x) := by
    rw [atom_progressions hr,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [integral_finsetSum]
  · exact sum_congr rfl fun _ _ => integral_const_mul ..
  exact fun l _ => (continuous_const.mul (entry_cont hw Y X T Ψ r l f x)).integrableOn_Icc

theorem row_expansion (hr : 0 < r) (hw : Continuous W) (Y : Series ι) (X B : ℝ)
    (Ψ : ℝ → ℂ) (x : ZMod p) :
    (∑ d ∈ Icc 1 ⌊B/r⌋₊,
      component p Y X (largeTime B r d) W Ψ (Mellin.window (largeTime B r d)) r d x) =
    ∑ l ∈ r.divisors, ((l:ℂ)/r)*rowPart p Y X B W Ψ r l x := by
  simp only [component,part_one hr hw,rowPart,partAt,mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem auxiliary_expansion (hw : Continuous W) (X B U V : ℝ) (a b : ℤ → ℂ)
    (Ψ : ℝ → ℂ) (x : ZMod p) :
    Arc.auxiliary p X B U V a b W Ψ x =
    ∑ r ∈ Icc 1 ⌊B⌋₊, ∑ l ∈ r.divisors, ((l:ℂ)/r)*rowPart p (input U V a b) X B W Ψ r l x := by
  rw [expansion_auxiliary hw]
  exact sum_congr rfl fun r hr => row_expansion (mem_Icc.mp hr).1 hw _ _ _ _ _

end
end
end Collisions.Mass
