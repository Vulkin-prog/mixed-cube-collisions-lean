module

public import MixedCube.TestBase
public import MixedCube.ConductorAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Paying for a conductor projection by a single progression estimate -/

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

variable {P P' : Test} {v₀ : ℕ → ℕ} {u₀ : ι → ℕ}

def rawTest (q c : ℕ) (n : ℕ) := if (n:ZMod q) = c then (1:ℂ) else 0

variable [NeZero q]

theorem sum_point_all (hc : c.Coprime q) (P : Test) :
    ∑ χ : DC q, point P c χ = P (rawTest q c) := by
  rw [sum_point]
  have hu := (ZMod.isUnit_iff_coprime c q).mpr hc
  refine congrArg P (funext fun n => ?_)
  simp only [rawTest,zeta, ← PrimeVariance.char_inv _ _ hu, sum_char_inv_mul_char_eq ℂ hu]
  split_ifs <;> simp <;> grind

theorem point_bound (hc : c.Coprime q) (h : ∀ i : ℕ, i.Coprime q → ‖P (rawTest q i)‖ ≤ A) :
    Projection.Bounded (point (q:=q) P c) A := by
  intro y
  let t := (c:ZMod q) * y.val⁻¹
  have ht : t.val.Coprime q := (ZMod.isUnit_iff_coprime ..).mp (by
    rw [ZMod.natCast_zmod_val]
    exact (FreeNumerator.unit_nat hc).mul (FreeNumerator.unit_inv y.isUnit))
  have he (χ : DC q) : point P c χ * χ y.val = point P t.val χ := by
    unfold point
    rw [mul_assoc,mul_comm (P _),← smul_eq_mul (χ y.val),← map_smul]
    refine congrArg _ (congrArg P (funext fun n => ?_))
    rw [Pi.smul_apply,smul_eq_mul]
    simp only [zeta,ZMod.natCast_zmod_val,t,map_mul,PrimeVariance.char_inv _ _ y.isUnit,
      starRingEnd_self_apply]
    ring
  simp_rw [he,sum_point_all ht]
  exact h _ ht

theorem error_price (hc : c.Coprime q) (h : ∀ i : ℕ, i.Coprime q → ‖P (rawTest q i)‖ ≤ A)
    (W : ℝ) : ‖error P W q c‖ ≤ (1+tau q^2)*A := by
  have hh := (point_bound hc h).pool_bound (upto W)
  have he : error P W q c = P (rawTest q c) - ∑ χ ∈ pool (upto W) q, point P c χ := by
    rw [sum_point,← map_sub]
    refine congrArg P (funext fun n => ?_)
    rw [Pi.sub_apply,rawTest,chiDelta]
    have hf : pool (upto W) q = univ.filter (fun χ : DC q => (χ.conductor:ℝ) ≤ W) := by
      ext χ
      rw [mem_pool,mem_pos (Nat.pos_of_ne_zero χ.conductor_ne_zero),mem_filter, and_iff_right (mem_univ _)]
    rw [hf]
  rw [he,add_mul,one_mul]
  exact (norm_sub_le ..).trans (add_le_add (h c hc) hh)

end
end
end Collisions.Progressions
