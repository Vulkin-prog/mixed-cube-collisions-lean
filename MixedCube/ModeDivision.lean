module

public import MixedCube.RowEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A common divisor test for zero frequencies and frequency collisions -/

namespace Collisions.Marked
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto ray ch l2)
open FreeNumerator.Conduct (pool mem_pool zeta chiDelta lifted)
open DirichletCharacter
open Complements.Central (tau Point Cover same target target_coe target_unit inside in_box below_power)
open Collisions.Progressions (Ambient Between Near Inner Small)
variable {ι κ μ : Type*} {p q c d j k l r i w z f m n g b u v t e L₀ D₀ q₁ q₂ r₁ r₂ n₁ n₂ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ ν ω σ x y ζ t₁ t₂ : ℝ} {a s s' : ℤ}
    {F G : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {E : Finset ι} {f₁ f₂ : ι → ℂ}


open Collisions.Progressions (rawTest Test test test_apply onSet onSet_apply span count_class)
open Collisions.Progressions (weighted weighted_apply)
open Complements.Central (divisor_totient tau_one)
variable {P P' : Test}
open FreeNumerator (mem_box card_box)
variable {s₀ t₀ : ℕ × ℕ} {w₀ w₁ : Quad} {S₀ T₀ : Finset Quad}
    {E₀ : Finset (ℕ × ℕ)} {b₀ : ι → ℕ} {c₀ : Quad → ℂ}
open Progressions (Thin large_squares)
open Progressions (pair pair_apply common)
variable {Λ : ℕ → ℂ}
open FreeNumerator (e_add e_sub e_neg e_std e_eq_of_mod e_zero norm_e phase_add phase_sub phase_neg
  phase_norm phase_nat_mul)
variable {s₁ s₂ : ℤ} {T₁ T₂ : Finset ℤ} {n₀ j₀ j₁ k₀ l₀ a₀ t₀' : ℕ}
variable {b₁ b₂ c₁ c₂ d₀ e₀ g₀ v₀ p₀ q₀ u₀ r₀ : ℕ} {a₁ a₂ η₁ η₂ : ℤ}
variable {τ : Tag} {row col row' col' : ℕ × ℕ}
variable {Λ₀ : ℕ × ℕ → ℂ}
variable {Rows Cols : Finset (ℕ × ℕ)} {α₀ β₀ : ℕ × ℕ → ℂ}
variable {x₀ y₀ x₁ y₁ : Atom} {Atoms : Finset Atom} {f₀ : Atom → ℂ}
variable {ψ₀ : ℕ → ℝ} {β₁ : ℕ → ℕ → ℤ → ℂ}
open FreeNumerator (e_reduce e_dvd)
variable {p₁ p₂ : Atom × Atom} {Pairs : Finset (Atom × Atom)}
variable {m₀ m₁ : Mode} {Ω : Finset Mode}

theorem int_cp (h : b.Coprime c) : IsCoprime (b:ℤ) c := by
  simpa only [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast] using h

theorem Column.bc_pos (h : Column τ N W col) : 0 < bc τ col := Nat.mul_pos h.bp h.cp

theorem Column.coprime_slope (h : Column τ N W col) :
    IsCoprime (bc τ col:ℤ) (τ.slope col) := by
  suffices IsCoprime (bc τ col:ℤ) ((τ.e:ℤ)*τ.b col-τ.c col) by
    rw [h.slope] at this
    exact this.of_mul_right_right
  rw [bc,Nat.cast_mul]
  have hb := int_cp h.cop
  apply IsCoprime.mul_left
  · rw [sub_eq_add_neg,add_comm]
    exact hb.neg_right.add_mul_right_right _
  have hc := int_cp (h.base.symm.mul_right h.cop.symm)
  rw [Nat.cast_mul] at hc
  simpa only [neg_one_mul,sub_eq_add_neg] using hc.add_mul_right_right (-1)

theorem Column.dvd (h : Column τ N W col) (h' : Column τ N W col')
    (hs : s ≠ 0)
    (he : s * τ.slope col * (bc τ col') = s' * τ.slope col' * (bc τ col)) :
    τ.b col ∈ (s * bc τ col').natAbs.divisors ∧ τ.c col ∈ (s * bc τ col').natAbs.divisors := by
  have hp := Int.natAbs_ne_zero.mpr (mul_ne_zero hs
    (show (bc τ col':ℤ) ≠ 0 by exact_mod_cast h'.bc_pos.ne'))
  have hd : bc τ col ∣ (s * bc τ col').natAbs := by
    rw [← Int.natCast_dvd]
    apply h.coprime_slope.dvd_of_dvd_mul_right
    rw [mul_right_comm,he]
    exact dvd_mul_left ..
  exact ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right ..).trans hd,hp⟩,
    Nat.mem_divisors.mpr ⟨(dvd_mul_left ..).trans hd,hp⟩⟩

theorem Column.ext (h : Column τ N W col) (h' : Column τ N W col')
    (hb : τ.b col = τ.b col') (hc : τ.c col = τ.c col') : col = col' :=
  Prod.ext (by rw [← h.first,← h'.first,hb]) (by rw [← h.second,← h'.second,hc])

theorem Column.cancel (h : Column τ N W col) (h' : Column τ N W col') (hw : W ≤ N)
    (he : s * τ.slope col * (bc τ col') = s' * τ.slope col * (bc τ col')) :
    s = s' := by
  exact mul_right_cancel₀ (h.ne hw) (mul_right_cancel₀
    (show (bc τ col':ℤ) ≠ 0 by exact_mod_cast h'.bc_pos.ne') he)

end
end
end Collisions.Marked
