module

public import MixedCube.MomentResources
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # A second counting moment for the weights of each masked sum -/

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


def price (Y : Series ι) (W : ℝ → ℂ) (B : ℝ) (r d : ℕ) :=
  massAt Y W (largeTime B r d) (largeTime B r d) r d

theorem price_nn (Y : Series ι) (W : ℝ → ℂ) (B : ℝ) (r d : ℕ) : 0 ≤ price Y W B r d :=
  mass_nn ..

theorem row_icc_pos (hr : r ∈ Icc 1 ⌊B⌋₊) : 1 ≤ ⌊B/r⌋₊ :=
  (factor_floor (mem_Icc.mp hr).1).mp (by rw [mul_one];exact (mem_Icc.mp hr).2)

theorem row_cap (hr : r ∈ Icc 1 ⌊B⌋₊) : ⌊B/r⌋₊ ≤ ⌊B⌋₊ :=
  (Nat.le_mul_of_pos_left _ (mem_Icc.mp hr).1).trans
    ((factor_floor (mem_Icc.mp hr).1).mpr le_rfl)

variable (h : Arc.Ranges p X B U V a b) (hC : Costs p X B C D W Ψ)

include h hC

theorem row_sq (hr : r ∈ Icc 1 ⌊B⌋₊) :
    ∑ d ∈ Icc 1 ⌊B/r⌋₊, price (input U V a b) W B r d ^ 2 ≤ D^10 := by
  rw [← two_sq]
  exact (pow_le_pow_left₀ (two_nn ..)
    ((large_mass h hr hC.tests.smooth.continuous hC.sup hC.div).trans hC.pay) 2).trans_eq
      (by ring)

theorem price_le (hr : r ∈ Icc 1 ⌊B⌋₊) (hd : d ∈ Icc 1 ⌊B/r⌋₊) :
    price (input U V a b) W B r d ≤ D^5 := by
  have := hC.pos
  exact le_of_sq_le_sq ((single_le_sum (f := fun i => price (input U V a b) W B r i ^ 2)
    (fun _ _ => sq_nonneg _) hd).trans ((row_sq h hC hr).trans_eq (by ring))) (by positivity)

theorem row_total (hr : r ∈ Icc 1 ⌊B⌋₊) :
    ∑ d ∈ Icc 1 ⌊B/r⌋₊, price (input U V a b) W B r d ≤ X*D^5 := by
  have := hC.pos
  refine (sum_le_sum fun d hd => price_le h hC hr hd).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (row_cap hr)).trans
    ((Nat.floor_le (zero_le_one.trans h.size)).trans (cut_le h))) (by positivity)

scoped instance factorial_nonzero (n : ℕ) : NeZero n.factorial :=
  ⟨(Nat.factorial_pos n).ne'⟩

theorem masked_mix [NeZero p] (hr : r ∈ Icc 1 ⌊B⌋₊) (hl : l ∈ r.divisors)
    (hd : d ∈ Icc 1 ⌊B/r⌋₊) :
    Mixture (factors X B C l (maskCost p (Nat.factorial ⌊B⌋₊) l) d)
      (price (input U V a b) W B r d)
      (partAt p (input U V a b) X (largeTime B r d) W Ψ r l d) := by
  have hl' := Nat.pos_of_mem_divisors hl
  have hd' := (mem_Icc.mp hd).1
  have hr' := (mem_Icc.mp hr).1
  have hk := (Nat.mul_le_mul_right d (Nat.le_of_dvd hr' (Nat.mem_divisors.mp hl).1)).trans
    (mem_Icc.mp (row_pos hr hd)).2
  exact part_mixture hC.uniform hC.tests.smooth.continuous (time_upper h.size hr' hd')
    (Nat.dvd_factorial (Nat.mul_pos hl' hd') hk) ((Nat.le_floor_iff
      (zero_le_one.trans h.size)).mp hk) hr' hl' _

end
end
end Collisions.Mass
