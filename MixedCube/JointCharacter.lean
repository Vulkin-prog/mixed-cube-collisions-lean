module

public import MixedCube.JointConductor
public import BilinearSampling.ConductorLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Chinese remaindering of the high conductor kernel -/

namespace Collisions.Progressions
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

variable {ι κ : Type*} {p q c d b₀ l₀ m₀ n₀ t₀ j k l r i w z f m n h D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ : ℝ} {a b e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {F₀ G₀ : ZMod p → ℂ} {s : Finset ι} {v₁ v₂ : ι → ℂ}

open Complements.Central
variable {b₁ d₁ t x₀ a₀ e₀ : ℕ} {x y : ℝ} {S₀ : Finset ℤ}
    {f₁ f₂ : ℕ → ℂ} {χ₁ χ₂ : DC d} {ψ₁ ψ₂ : DC m}

theorem delta_high [NeZero q] (hc : c.Coprime q) (W : ℝ) (n : ℕ) :
    chiDelta W q c n = (q.totient:ℂ)⁻¹ *
      ∑ χ : DC q with W < (χ.conductor:ℝ), zeta c n χ := by
  have hu := (ZMod.isUnit_iff_coprime c q).mpr hc
  have hh : (if (n:ZMod q) = c then (1:ℂ) else 0) =
      (q.totient:ℂ)⁻¹ * ∑ χ : DC q, zeta c n χ := by
    simp only [zeta, ← PrimeVariance.char_inv _ _ hu, sum_char_inv_mul_char_eq ℂ hu]
    split_ifs <;> simp <;> grind
  rw [chiDelta,hh,← mul_sub]
  refine congrArg _ ?_
  rw [sum_filter,sum_filter,← sum_sub_distrib]
  exact sum_congr rfl fun χ _ => by split_ifs <;> simp <;> linarith

theorem delta_zero (h : ¬n.Coprime q) (hc : c.Coprime q) (W : ℝ) :
    chiDelta W q c n = 0 := by
  have hu := mt (ZMod.isUnit_iff_coprime n q).mp h
  have he : (n:ZMod q) ≠ c := fun eq => hu (eq.symm ▸ (ZMod.isUnit_iff_coprime c q).mpr hc)
  simp [chiDelta,he,zeta,MulChar.map_nonunit _ hu]

theorem join_apply (χ : DC d) (ψ : DC m) (n : ℕ) :
    join (χ,ψ) n = χ n * ψ n := by
  by_cases hn : n.Coprime (d*m)
  · have h := (ZMod.isUnit_iff_coprime ..).mpr hn
    have H {q : ℕ} (hd : q ∣ d*m) (χ : DC q) :
        changeLevel hd χ n = χ n := by
      simpa only [IsUnit.unit_spec,ZMod.cast_natCast hd] using
        changeLevel_eq_cast_of_dvd χ hd h.unit
    rw [join,MulChar.mul_apply,H,H]
  rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime ..).mp hn)]
  rw [Nat.coprime_mul_iff_right,not_and_or] at hn
  rcases hn with h|h
  · rw [MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime ..).mp h),zero_mul]
  · rw [MulChar.map_nonunit ψ (mt (ZMod.isUnit_iff_coprime ..).mp h),mul_zero]

theorem join_zeta (χ : DC d) (ψ : DC m) (c n : ℕ) :
    zeta c n (join (χ,ψ)) = zeta c n χ * zeta c n ψ := by
  simp only [zeta,join_apply,map_mul];ring

end
end
end Collisions.Progressions
