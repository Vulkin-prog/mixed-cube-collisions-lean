module

public import MixedCube.PeriodWitness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Counting units in a real dyadic interval by adjacent pairs -/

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
omit [NeZero q]

theorem good_mass (hm : 4 ≤ M) : M/4 ≤ ∑ i ∈ dyad M, good q i := by
  let I := Ioc ⌊M⌋ (⌊2*M⌋-1)
  have hc : M/2 ≤ (I.card:ℝ) := by
    have hu : ⌊M⌋+1 ≤ ⌊2*M⌋ := Int.le_floor.mpr (by push_cast;linarith [Int.floor_le M])
    rw [show I = _ from rfl,Int.card_Ioc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    push_cast
    linarith [Int.floor_le M,Int.lt_floor_add_one (2*M)]
  have hs : I ⊆ dyad M := Ioc_subset_Ioc_right (by omega)
  have h₁ := sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => good_nn (q := q) i)
  have h₂ : (∑ i ∈ I, good q (i+1)) ≤ ∑ i ∈ dyad M, good q i := by
    refine sum_le_sum_of_injOn (· + 1) (fun _ _ _ _ h => add_right_cancel h) ?_
      (fun _ _ => le_rfl) (fun i _ _ => good_nn i)
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have h₃ := sum_le_sum (s := I) fun i _ => good_pair (q := q) i
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at h₃
  linarith

end
end
end Collisions.ModelBound
