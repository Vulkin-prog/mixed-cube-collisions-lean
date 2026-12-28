module

public import MixedCube.SmallModuli
public import MixedCube.ClassSpacing
public import FreeNumerator.WeightData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Arbitrary conductor cutoffs from all reduced classes at one -/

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

open FreeNumerator.Conduct (twistI chare chare_nn in_window window one_dyad)
open FreeNumerator (cover cover_mem cover_pos)

variable [NeZero q]

theorem point_translate (hc : c.Coprime q) (y : (ZMod q)ˣ) :
    ∃ r : ℕ, r.Coprime q ∧ ∀ χ : DC q, point P c χ * χ y.val = point P r χ := by
  let t := (c:ZMod q) * y.val⁻¹
  have ht : t.val.Coprime q := (ZMod.isUnit_iff_coprime ..).mp (by
    rw [ZMod.natCast_zmod_val]
    exact (FreeNumerator.unit_nat hc).mul (FreeNumerator.unit_inv y.isUnit))
  refine ⟨_,ht,fun χ => ?_⟩
  rw [point_read,point_read,ZMod.natCast_zmod_val]
  unfold t
  rw [map_mul,PrimeVariance.char_inv _ _ y.isUnit,map_mul,starRingEnd_self_apply]
  ring

theorem transfer (hc : c.Coprime q) (hw : 1 ≤ W)
    (h : ∀ i : ℕ, i.Coprime q → ‖error P 1 q i‖ ≤ A) :
    ‖error P W q c‖ ≤ tau q^2*A := by
  let z (χ : DC q) := if (1:ℝ) < χ.conductor then point P c χ else 0
  have hb : Projection.Bounded z A := by
    intro y
    obtain ⟨r,hr,he⟩ := point_translate (P:=P) hc y
    have hu := h r hr
    rw [sum_high hr,sum_filter] at hu
    simpa only [z,ite_mul,he,zero_mul] using hu
  let I := q.divisors.filter (fun i : ℕ => W < i)
  have he (χ : DC q) : χ.conductor ∈ I ↔ W < (χ.conductor:ℝ) := by
    rw [mem_filter,and_iff_right (Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne q⟩)]
  rw [sum_high hc]
  refine le_trans ?_ (hb.pool_bound I)
  apply le_of_eq
  congr 1
  simp only [pool,sum_filter,he,z]
  refine sum_congr rfl fun χ _ => ?_
  split_ifs <;> first | rfl | linarith

omit [NeZero q] in
theorem principal (hq : 0 < q) (hc : c.Coprime q) (P : Test) :
    error P 1 q c = P (FreeNumerator.delta q c) := by
  rw [error,funext (FreeNumerator.Weights.principal hq hc)]

omit [NeZero q] in
theorem All.transfer (h : All P Q 1 B) (hw : 1 ≤ W) (hz : ∀ q ∈ box Q, tau q ≤ Z) :
    All P Q W (Z^2*B) := by
  obtain ⟨E,he,hb,hE⟩ := h
  refine ⟨fun q => Z^2*E q,fun q hq => mul_nonneg (sq_nonneg _) (he q hq),?_,?_⟩
  · rw [← mul_sum];exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  intro q hq c hc
  have : NeZero q := ⟨(in_box hq).ne'⟩
  exact (Progressions.transfer hc hw (hE q hq)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (hz q hq) 2) (he q hq))

end
end
end Collisions.Progressions
