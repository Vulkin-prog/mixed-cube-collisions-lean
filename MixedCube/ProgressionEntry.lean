module

public import MixedCube.PeriodMask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # The normalized coefficient for a single progression -/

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


def entry (l : ℕ) (s : Band) := (s.1:ℂ)/l * gauss s * amplitude s.1 l s.2.character

theorem entry_norm (hr : 0 < s.1) (hl : 0 < l) : ‖entry l s‖ ≤ √(s.1:ℝ) := by
  have hh : (0:ℝ) < s.1 := by exact_mod_cast hr
  rw [entry,norm_mul,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast,
    gauss_norm hr]
  refine (mul_le_mul_of_nonneg_left (amplitude_norm ..) (by positivity)).trans_eq ?_
  have ht := Real.sqrt_pos.mpr hh
  field_simp
  nlinarith [Real.sq_sqrt hh.le]

theorem entry_exact (hr : 0 < s.1) (hl : 0 < l) (X : ℝ) (Ψ : ℝ → ℂ) (t : ℝ)
    (x : ZMod p) :
    ((l:ℂ)/s.1)*(entry l s * maskedTerm p X Ψ l s.2 t x) =
    (if l ∣ x.val then gauss s * amplitude s.1 l s.2.character * s.2.value (x.val/l) *
      archTerm p X Ψ t x else 0) := by
  unfold maskedTerm entry
  split
  · field_simp
  simp

theorem atom_progressions (hr : 0 < s.1) (X : ℝ) (Ψ : ℝ → ℂ) (t : ℝ)
    (x : ZMod p) :
    atom p X Ψ s t x = ∑ l ∈ s.1.divisors, ((l:ℂ)/s.1) *
      (entry l s * maskedTerm p X Ψ l s.2 t x) := by
  simp only [atom,profile_eq hr,score,divisorTrace,mul_sum,sum_mul]
  refine sum_congr rfl fun l hl => ?_
  rw [entry_exact hr (Nat.pos_of_mem_divisors hl)]
  simp only [Frequency.value]
  split <;> ring

def partAt (p : ℕ) (Y : Series ι) (X T : ℝ) (W Ψ : ℝ → ℂ) (r l d : ℕ)
    (x : ZMod p) :=
  ∑ f ∈ group d, ∫ t in Mellin.window T, (weight Y W T (r,f) t * entry l (r,f)) *
    maskedTerm p X Ψ l f t x

def rowPart (p : ℕ) (Y : Series ι) (X B : ℝ) (W Ψ : ℝ → ℂ) (r l : ℕ) (x : ZMod p) :=
  ∑ d ∈ Icc 1 ⌊B/r⌋₊, partAt p Y X (largeTime B r d) W Ψ r l d x

theorem masked_cont (X : ℝ) (Ψ : ℝ → ℂ) (l : ℕ) (f : Frequency) (x : ZMod p) :
    Continuous (fun t => maskedTerm p X Ψ l f t x) := by
  by_cases h : l ∣ x.val
  · simp only [maskedTerm,ite_eq_left h]
    unfold archTerm additive
    fun_prop
  simp only [maskedTerm,ite_eq_right h]
  exact continuous_const

end
end
end Collisions.Mass
