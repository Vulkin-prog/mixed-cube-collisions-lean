module

public import MixedCube.TailMember
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Two summation orders over the product of a conductor and a quotient -/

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


def collect {κ : Type*} [AddCommMonoid κ] (v : ℕ → ℕ → κ) (k : ℕ) :=
  ∑ d ∈ k.divisors, v (k/d) d

theorem collect_sum {κ : Type*} [AddCommMonoid κ] (A : ℝ) (v : ℕ → ℕ → κ) :
    ∑ k ∈ Icc 1 ⌊A⌋₊, collect v k =
      ∑ r ∈ Icc 1 ⌊A⌋₊, ∑ d ∈ Icc 1 ⌊A/r⌋₊, v r d := by
  unfold collect
  rw [sum_split_level]
  refine sum_congr rfl fun r hr => ?_
  rw [← sum_filter,row_icc _ (mem_Icc.mp hr).1]
  exact sum_congr rfl fun _ hd => by rw [Nat.mul_div_cancel _ (mem_Icc.mp hd).1]

theorem factors_of_level (hk : k ∈ Icc 1 ⌊A⌋₊) (hd : d ∈ k.divisors) :
    k/d ∈ Icc 1 ⌊A⌋₊ ∧ d ∈ Icc 1 ⌊A/(k/d:ℕ)⌋₊ := by
  have hp := (mem_Icc.mp hk).1
  have hl := Nat.pos_of_mem_divisors hd
  have he := (Nat.mem_divisors.mp hd).1
  have hu := Nat.div_pos (Nat.le_of_dvd hp he) hl
  exact ⟨mem_Icc.mpr ⟨hu,(Nat.div_le_self ..).trans (mem_Icc.mp hk).2⟩,
    mem_Icc.mpr ⟨hl,(factor_floor hu).mp (by rw [Nat.div_mul_cancel he];exact (mem_Icc.mp hk).2)⟩⟩

theorem collect_nn (hw : ∀ r d, 0 ≤ w₁ r d) (k : ℕ) : 0 ≤ collect w₁ k :=
  sum_nonneg fun _ _ => hw _ _

theorem fourth_collect (w₁ : ℕ → ℕ → ℝ) (hd : DivisorBound ⌊A⌋₊ D)
    (hk : k ∈ Icc 1 ⌊A⌋₊) :
    collect w₁ k ^ 4 ≤ D^3 * collect (fun r d => w₁ r d ^ 4) k := by
  have hh : ∑ _ ∈ k.divisors, (1:ℝ) ≤ D := by simpa using hd k hk
  simpa only [collect,one_mul] using weighted_fourth
    (fun _ _ => zero_le_one) hh (fun d => w₁ (k/d) d)

def sumAt (p : ℕ) (Y : Series ι) (X : ℝ) (τ : ℕ → ℝ) (W Ψ : ℝ → ℂ)
    (E : ℕ → ℕ → Set ℝ) (k : ℕ) (x : ZMod p) :=
  collect (fun r d => component p Y X (τ (r*d)) W Ψ (E r d) r d x) k

theorem synthesis_sum (p : ℕ) (Y : Series ι) (X A : ℝ) (τ : ℕ → ℝ) (W Ψ : ℝ → ℂ)
    (E : ℕ → ℕ → Set ℝ) :
    synthesis p Y X A τ W Ψ E = fun z => ∑ k ∈ Icc 1 ⌊A⌋₊, sumAt p Y X τ W Ψ E k z :=
  funext fun _ => (collect_sum _ _).symm

end
end
end Collisions.Mass
