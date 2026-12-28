module

public import KloostermanComplements.TotalResponse
public import FreeNumerator.TransferSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Conductors on an arbitrary coprime product -/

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

theorem first_conductor (h : χ.conductor.Coprime ψ.conductor) :
    χ.conductor ∣ (χ*ψ).conductor := by
  apply h.dvd_of_dvd_mul_right
  have he := (conductor_mul_dvd_lcm_conductor (χ*ψ) ψ⁻¹).trans (Nat.lcm_dvd_mul ..)
  rwa [mul_inv_cancel_right,conductor_inv] at he

theorem pair_conductor (h : χ.conductor.Coprime ψ.conductor) :
    (χ*ψ).conductor = χ.conductor*ψ.conductor := by
  apply Nat.dvd_antisymm ((conductor_mul_dvd_lcm_conductor ..).trans (Nat.lcm_dvd_mul ..))
  exact h.mul_dvd_of_dvd_of_dvd (first_conductor h) (by rw [mul_comm];exact first_conductor h.symm)

def join (w : DC d × DC m) : DC (d*m) :=
  changeLevel (dvd_mul_right d m) w.1 * changeLevel (dvd_mul_left m d) w.2

theorem card_dc (q : ℕ) [NeZero q] : Fintype.card (DC q) = q.totient := by
  rw [← Nat.card_eq_fintype_card]
  exact card_eq_totient_of_hasEnoughRootsOfUnity ℂ q

variable [NeZero d] [NeZero m]

theorem join_conductor (hc : d.Coprime m) (χ : DC d) (ψ : DC m) :
    (join (χ,ψ)).conductor = χ.conductor * ψ.conductor := by
  have h := (hc.of_dvd_left χ.conductor_dvd_level).of_dvd_right ψ.conductor_dvd_level
  unfold join
  rw [pair_conductor,conductor_changeLevel,conductor_changeLevel]
  rw [conductor_changeLevel,conductor_changeLevel]
  exact h

theorem join_one (hc : d.Coprime m) (h : join (χ₁,ψ₁) = 1) : χ₁ = 1 ∧ ψ₁ = 1 := by
  have he := join_conductor hc χ₁ ψ₁
  rw [h,conductor_one] at he
  rw [eq_one_iff_conductor_eq_one,eq_one_iff_conductor_eq_one]
  exact ⟨Nat.eq_one_of_dvd_one (by rw [he];exact dvd_mul_right _ _),
    Nat.eq_one_of_dvd_one (by rw [he];exact dvd_mul_left _ _)⟩

theorem join_bijective (hc : d.Coprime m) : Function.Bijective (@join d m) := by
  rw [Fintype.bijective_iff_injective_and_card,Fintype.card_prod,card_dc,card_dc,
    card_dc,Nat.totient_mul hc]
  refine ⟨?_,rfl⟩
  rintro ⟨χ,ψ⟩ ⟨χ',ψ'⟩ h
  have he : join (χ/χ',ψ/ψ') = 1 := by
    simp only [join,map_div] at *
    rw [div_mul_div_comm]
    exact div_eq_one.mpr h
  obtain ⟨h₁,h₂⟩ := join_one hc he
  rw [div_eq_one.mp h₁,div_eq_one.mp h₂]

end
end
end Collisions.Progressions
