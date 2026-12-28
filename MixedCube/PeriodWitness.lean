module

public import MixedCube.PeriodDetection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # An oscillating multiplicative character above the model cutoff -/

namespace Collisions.ModelBound
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter MeasureTheory Separate Shifts Mass Cube Rectangles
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

variable {γ σ u ρ : ℝ} [NeZero p] {G₁ G₂ : ZMod p → ℂ}

variable [NeZero q] [NeZero R] {χ : DirichletCharacter ℂ q}
    {v : ZMod q → ℂ} {τ₀ : ZMod R → ZMod p}

variable [Fact q.Prime]

theorem exists_witness (hq : 2 < q) :
    ∃ χ : DirichletCharacter ℂ q, ∑ z, χ z = 0 := by
  let u : ZMod q := ((2:ℕ):ZMod q)
  have he : u.val = 2 := ZMod.val_natCast_of_lt hq
  have hn : u ≠ 0 := by intro h;rw [h,ZMod.val_zero] at he;omega
  have hu : u ≠ 1 := by
    intro h
    have hh := congrArg ZMod.val (show u = ((1:ℕ):ZMod q) by simpa using h)
    rw [he,ZMod.val_natCast_of_lt (by omega)] at hh
    omega
  obtain ⟨χ,hχ⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ hu
  exact ⟨χ,MulChar.sum_eq_zero_of_ne_one fun h =>
    hχ (by rw [h,MulChar.one_apply (isUnit_iff_ne_zero.mpr hn)])⟩

def good (q : ℕ) (i : ℤ) := if (i:ZMod q) = 0 then (0:ℝ) else 1

omit [NeZero q] [Fact q.Prime] in
theorem good_nn (i : ℤ) : 0 ≤ good q i := by unfold good;split <;> norm_num

omit [NeZero q] in
theorem good_pair (i : ℤ) : 1 ≤ good q i + good q (i+1) := by
  by_cases he : (i:ZMod q) = 0
  · simp [good,he]
  exact (le_add_of_nonneg_right (a := 1) (good_nn (q := q) (i+1))).trans_eq (by simp [good,he])

def multiplicative (χ : DirichletCharacter ℂ q) (i : ℤ) := χ⁻¹ i

omit [NeZero q] in
theorem multiplicative_inputs (χ : DirichletCharacter ℂ q) (U V : ℝ) :
    Inputs U V (multiplicative χ) (multiplicative χ) :=
  ⟨fun i _ => (χ⁻¹).norm_le_one i,fun j _ => (χ⁻¹).norm_le_one j⟩

omit [NeZero q] in
theorem good_product (χ : DirichletCharacter ℂ q) (i : ℤ) :
    multiplicative χ i * χ i = (good q i:ℂ) := by
  unfold multiplicative good
  split
  next h => rw [χ.map_nonunit (by rw [h];exact not_isUnit_zero),mul_zero,Complex.ofReal_zero]
  next h => rw [← MulChar.mul_apply,inv_mul_cancel,MulChar.one_apply
      (isUnit_iff_ne_zero.mpr h),Complex.ofReal_one]

end
end
end Collisions.ModelBound
