module

public import MixedCube.WeightedFourth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Pointwise convexity using only active divisors -/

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


theorem inactive (h : ¬ l ∣ x.val) (Y : Series ι) (X B : ℝ) (W Ψ : ℝ → ℂ) (r : ℕ) :
    rowPart p Y X B W Ψ r l x = 0 := by
  simp [rowPart,partAt,maskedTerm,h]

theorem convex_rows (Y : Series ι) (X B : ℝ) (W Ψ : ℝ → ℂ) (x : ZMod p)
    (hu : ∑ r ∈ Icc 1 ⌊B⌋₊, ∑ l ∈ r.divisors, (if l ∣ x.val then (l:ℝ)/r else 0) ≤ A) :
    ‖∑ r ∈ Icc 1 ⌊B⌋₊, ∑ l ∈ r.divisors, (l:ℂ)/r*rowPart p Y X B W Ψ r l x‖^4 ≤
      A^3*∑ r ∈ Icc 1 ⌊B⌋₊, ∑ l ∈ r.divisors, (l:ℝ)/r*‖rowPart p Y X B W Ψ r l x‖^4 := by
  let S := (Icc 1 ⌊B⌋₊).sigma Nat.divisors
  let w (a : Σ _ : ℕ, ℕ) := if a.2 ∣ x.val then (a.2:ℝ)/a.1 else 0
  let f (a : Σ _ : ℕ, ℕ) := rowPart p Y X B W Ψ a.1 a.2 x
  have he : ∑ a ∈ S, w a ≤ A := by rw [show S = _ from rfl,sum_sigma];exact hu
  have hw (a : Σ _ : ℕ, ℕ) (_ : a ∈ S) : 0 ≤ w a := by unfold w;split <;> positivity
  have hn := weighted_fourth hw he (fun i => ‖f i‖)
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 4) (hn.trans_eq ?_)
  · unfold S
    rw [sum_sigma]
    refine (norm_sum_le _ _).trans (sum_le_sum fun r _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_))
    simp only [w,f,norm_mul,norm_div,Complex.norm_natCast]
    split
    · exact le_rfl
    next ht => simp [inactive ht]
  · unfold S
    rw [sum_sigma]
    refine congrArg (_ * ·) (sum_congr rfl fun r _ => sum_congr rfl fun l _ => ?_)
    simp only [w,f]
    split
    · rfl
    next ht => simp [inactive ht]

variable (h : Arc.Ranges p X B U V a b) (hC : Costs p X B C D W Ψ)

include h hC

theorem harmonic_control : harmonicMass ⌊B⌋₊ ≤ D := by
  have hb := zero_le_one.trans h.size
  have hh : (⌊B⌋₊:ℝ) ≤ p := (Nat.floor_le hb).trans ((cut_le h).trans (by linarith [h.lo]))
  exact (harmonic_upper _).trans ((add_le_add le_rfl
    (Real.log_le_log (Nat.cast_pos.mpr (Nat.floor_pos.mpr h.size)) hh)).trans hC.log)

theorem weighted_aux (x : ZMod p) :
    ‖Arc.auxiliary p X B U V a b W Ψ x‖^4 ≤
      (D^2)^3 * ∑ r ∈ Icc 1 ⌊B⌋₊, ∑ l ∈ r.divisors,
        (l:ℝ)/r * ‖rowPart p (input U V a b) X B W Ψ r l x‖^4 := by
  by_cases hz : x.val = 0
  · have he : Ψ 0 = 0 := not_ne_iff.mp fun hn => by have := (hC.tests.range _ hn).1;norm_num at this
    have hu : Arc.auxiliary p X B U V a b W Ψ x = 0 := by simp [Arc.auxiliary,Arc.model,hz,he]
    rw [hu,norm_zero,zero_pow (by decide : 4 ≠ 0)]
    positivity
  rw [auxiliary_expansion hC.tests.smooth.continuous]
  refine convex_rows _ _ _ _ _ _ ?_
  exact (common_weight _ _ (Nat.pos_of_ne_zero hz)).trans
    ((mul_le_mul (hC.residue x) (harmonic_control h hC) (harmonic_nn _) hC.pos.le).trans_eq
      (sq _).symm)

end
end
end Collisions.Mass
