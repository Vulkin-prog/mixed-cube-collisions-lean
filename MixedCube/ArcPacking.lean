module

public import MixedCube.ClosestStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Packing the orbit inside a cell at reciprocal scale -/

namespace Collisions.Arc
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model FourierModel Filter MeasureTheory PrimeVariance PrimeVariance.Height
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate FourierTransform SchwartzMap Topology

variable {p R q d l r i j g k w z : ℕ} {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n h : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ} {s : RationalPoint}
    {Y : Series ι} {P : ℕ → ℂ} {t u v y : ℝ} {w₀ g₀ : 𝓢(ℝ, ℂ)}


theorem Avoid.cell (h : Avoid (U*V) D ξ) (hd : 0 < D) (hu : D ≤ U)
    (hv : U ≤ V) (hl : 4*V ≤ L) (hi : Block I U)
    (hc : ∀ i ∈ I, ∀ j ∈ I, Near (((i:ℤ)-j:ℤ)*ξ) (1/L)) :
    (I.card:ℝ) ≤ 2*(U/D) := by
  have hp := hd.trans_le hu
  have ht := (one_le_div hd).mpr hu
  suffices (I.card:ℝ) ≤ 1 + U/D by linarith
  by_cases hh : ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ |(i:ℝ)-j| < D
  · obtain ⟨i,hi',j,hj,hne,hgap,hmin⟩ := closest_pair I D hh
    have hm : 0 < |(i:ℝ)-j| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
    have hg : |(((i:ℤ)-j:ℤ):ℝ)| < D := by simpa using hgap
    refine le_trans (packing (fun i : ℕ => (i:ℝ)) hm
      (by positivity : 0 ≤ |(i:ℝ)-j| * (U/D)) ?_ hmin) (by field_simp;exact le_rfl)
    intro a ha b hb
    have hh := closest_step h hp hv hl (gap_le hi hi' hj) (gap_le hi ha hb)
      (sub_ne_zero.mpr (by exact_mod_cast hne)) hg (hc i hi' j hj) (hc a ha b hb)
    exact (le_abs_self _).trans (by simpa using hh)
  push Not at hh
  refine packing (fun i : ℕ => (i:ℝ)) hd hp.le ?_ hh
  intro i hi' j hj
  exact (le_abs_self _).trans (by simpa using gap_le hi hi' hj)

theorem Avoid.bin (h : Avoid (U*V) D ξ) (hd : 0 < D) (hu : D ≤ U)
    (hv : U ≤ V) (hq : 4*V ≤ q) (hi : Block I U) (l : ℕ) :
    ((PrimeVariance.Height.bucket I (binNumber q (orbit ξ)) l).card:ℝ) ≤ 2*(U/D) := by
  have hq' : 0 < q := Nat.cast_pos.mp (by linarith : 0 < (q:ℝ))
  exact h.cell hd hu hv hq (fun _ h => hi _ (mem_filter.mp h).1)
    fun _ hi _ hj => coincidence hq' ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

end
end
end Collisions.Arc
