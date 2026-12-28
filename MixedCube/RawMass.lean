module

public import MixedCube.ShortPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Second counting norm in the conductor and total mass in the small box -/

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


theorem dual_two {G : ℕ → ℝ} (hg : ∀ i, 0 ≤ G i) (ha : 0 ≤ A)
    (hu : ∀ Λ : ℕ → ℝ, (∀ i ∈ I, 0 ≤ Λ i) → (∑ i ∈ I, Λ i^2 ≤ 1) →
      ∑ i ∈ I, Λ i*G i ≤ A) : two I G ≤ A := by
  by_cases hh : two I G ≤ 0
  · exact hh.trans ha
  have hp := not_le.mp hh
  have he := hu (fun i => G i / two I G) (fun i _ => div_nonneg (hg i) hp.le)
  simp only [div_pow,div_mul_eq_mul_div,← sum_div,← sq,← two_sq] at he
  apply le_of_mul_le_mul_right _ hp
  rw [← sq]
  exact (div_le_iff₀ hp).mp (he (by rw [div_self (by positivity)]) )

theorem raw_large (h : Arc.Ranges p X B U V a b) (hh : r ∈ Icc 1 ⌊B⌋₊) (hd : DivisorBound r D) :
    two (Icc 1 ⌊B/r⌋₊) (fun k => raw (input U V a b) r k (largeTime B r k)) ≤
      D^2*gridCost := by
  have hu := (zero_lt_one.trans_le h.size).trans_le h.short
  refine dual_two (fun _ => raw_nn ..) (mul_nonneg (sq_nonneg _) grid_pos.le)
    (fun Λ hΛ he => ?_)
  exact dual_estimate hu (hu.trans_le h.order) h.left h.right (left_control h hh he)
    (global_long h hh) hΛ hd (mem_Icc.mp hh).1

theorem raw_small (h : Arc.Ranges p X B U V a b) (hz : 1 ≤ Z) (hu : Z^3 ≤ U)
    (hh : r ∈ Icc 1 ⌊Z⌋₊) (hd : DivisorBound r D) :
    (∑ k ∈ Icc 1 ⌊Z/r⌋₊, raw (input U V a b) r k (100*Z)) ≤ D^2*gridCost := by
  have hp := (zero_lt_one.trans_le h.size).trans_le h.short
  simpa only [full,one_mul] using dual_estimate hp (hp.trans_le h.order) h.left h.right
    (box_control hz hu hh) (box_control hz (hu.trans h.order) hh)
    (fun _ _ => zero_le_one) hd (mem_Icc.mp hh).1

end
end
end Collisions.Mass
