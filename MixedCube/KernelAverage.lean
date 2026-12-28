module

public import MixedCube.RawEstimate
public import FreeNumerator.Sparse
public import FreeNumerator.TransferSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Projecting onto a divisibility condition by averaging over a kernel -/

namespace Collisions.Projection
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto denom den_pos den_dvd ray ch recPhase l2 Ksum
  freeMax highSet)
open FreeNumerator.Conduct (pool mem_pool project coef mem_pos complete chiDelta zeta)
open DirichletCharacter

variable {ι κ : Type*} {p q c d j k l r i w z f m n h D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ : ℝ} {a b e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {F₀ G₀ : ZMod p → ℂ} {s : Finset ι} {v₁ v₂ : ι → ℂ}

variable [NeZero q]

theorem kernel_orth (hd : d ∣ q) (χ : DC q) :
    ∑ y : (ZMod.unitsMap hd).ker, χ y.val.val =
      if χ.conductor ∣ d then (Fintype.card (ZMod.unitsMap hd).ker:ℂ) else 0 := by
  have he : χ.conductor ∣ d ↔ (ZMod.unitsMap hd).ker ≤ χ.toUnitHom.ker :=
    (mem_conductorSet_iff_conductor_dvd χ hd).symm.trans (factorsThrough_iff_ker_unitsMap hd)
  split
  next h =>
    have hu (y : (ZMod.unitsMap hd).ker) : χ y.val.val = 1 := by
      rw [← MulChar.coe_toUnitHom,MonoidHom.mem_ker.mp (he.mp h y.property)]
      rfl
    simp [hu]
  next h =>
    obtain ⟨u,hu⟩ : ∃ u : (ZMod.unitsMap hd).ker, χ u.val.val ≠ 1 := by
      by_contra! h₁
      apply h
      rw [he]
      intro u hu
      exact MonoidHom.mem_ker.mpr (Units.ext (h₁ ⟨u,hu⟩))
    have hh : χ u.val.val * (∑ y : (ZMod.unitsMap hd).ker, χ y.val.val) =
        ∑ y : (ZMod.unitsMap hd).ker, χ y.val.val := by
      rw [mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun y => (map_mul χ _ _).symm
    exact (mul_eq_zero.mp (show (χ u.val.val-1)*(∑ y : (ZMod.unitsMap hd).ker,
      χ y.val.val) = 0 by rw [sub_mul,hh,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr hu)

def Bounded (z : DC q → ℂ) (A : ℝ) :=
  ∀ y : (ZMod q)ˣ, ‖∑ χ : DC q, z χ * χ y.val‖ ≤ A

theorem Bounded.dvd {z : DC q → ℂ} (hz : Bounded z A) (hd : d ∣ q) :
    ‖∑ χ : DC q with χ.conductor ∣ d, z χ‖ ≤ A := by
  have he : ∑ y : (ZMod.unitsMap hd).ker, ∑ χ : DC q, z χ * χ y.val.val =
      (∑ χ : DC q with χ.conductor ∣ d, z χ) * Fintype.card (ZMod.unitsMap hd).ker := by
    rw [sum_comm,sum_filter,sum_mul]
    refine sum_congr rfl fun χ _ => ?_
    rw [← mul_sum,kernel_orth]
    split <;> simp
  have hh := norm_sum_le_of_le (univ : Finset (ZMod.unitsMap hd).ker) (fun y _ => hz y.val)
  rw [he,norm_mul,Complex.norm_natCast,sum_const,card_univ,nsmul_eq_mul,mul_comm] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

end
end
end Collisions.Projection
