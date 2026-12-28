module

public import MixedCube.RationalPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The part supported on the shared primes of the short arguments -/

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

def commonPart (p : ℕ × ℕ) := p.1.gcd p.2

def repeated (p : ℕ × ℕ) :=
  if h : 0 < p.1 then (Progressions.take_block h (Nat.gcd_dvd_left p.1 p.2)).choose else 1

structure Stripped (d v : ℕ) (p : ℕ × ℕ) : Prop where
  left : d ∣ p.1
  right : v ∣ p.2
  common : v = commonPart p
  contains : v ∣ d
  cop : d.Coprime (p.1/d)
  support : ∃ k : ℕ, k ≠ 0 ∧ d ∣ v^k

theorem repeated_spec (hp : 0 < s₀.1) :
    Stripped (repeated s₀) (commonPart s₀) s₀ := by
  rw [repeated,dite_eq_left hp]
  obtain ⟨hl,hr,hc,hs⟩ :=
    (Progressions.take_block hp (Nat.gcd_dvd_left s₀.1 s₀.2)).choose_spec
  exact ⟨hl,Nat.gcd_dvd_right ..,rfl,hr,hc,hs⟩

namespace Stripped
variable (h : Stripped d v s₀)
include h

theorem small (hp : clean N W s₀) : (d:ℝ) ≤ W^3 := by
  obtain ⟨hi,ht,hv⟩ := hp
  obtain ⟨k,hk,hde⟩ := h.support
  obtain ⟨j,l,hj,hl⟩ := exists_sq_mul_squarefree d
  have hd := h.left
  rw [← hj] at hd hde ⊢
  have hdv := (hl.dvd_pow_iff_dvd hk).mp ((dvd_mul_left ..).trans hde)
  have hjv := ht j ((dvd_mul_right ..).trans hd)
  have hpos : 0 < v := by
    rw [h.common]
    exact Nat.gcd_pos_of_pos_left _ (in_box (mem_product.mp hi).1)
  have hlv : (l:ℝ) ≤ W := (Nat.cast_le.mpr (Nat.le_of_dvd hpos hdv)).trans (by rw [h.common];exact hv)
  push_cast
  rw [show W^3 = W^2*W by ring]
  gcongr

theorem cross (hp : 0 < s₀.1) : (s₀.1/v).Coprime (s₀.2/v) := by
  rw [h.common]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hp)

theorem base (hp : 0 < s₀.1) : (d/v).Coprime (s₀.2/v) ∧ (s₀.1/d).Coprime (s₀.2/v) := by
  have hv := Nat.pos_of_dvd_of_pos h.contains (Nat.pos_of_dvd_of_pos h.left hp)
  have he : s₀.1/v = d/v * (s₀.1/d) := by
    apply Nat.eq_of_mul_eq_mul_left hv
    rw [Nat.mul_div_cancel' (h.contains.trans h.left),← mul_assoc,Nat.mul_div_cancel' h.contains,
      Nat.mul_div_cancel' h.left]
  exact Nat.coprime_mul_iff_left.mp (he ▸ h.cross hp)
end Stripped

end
end
end Collisions.Marked
