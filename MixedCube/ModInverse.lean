module

public import MixedCube.MatchResidue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Manipulating reciprocal phases without primality assumptions -/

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

def invN (q u : ℕ) := ((u:ZMod q)⁻¹).val

def spin (u q : ℕ) (s : ℤ) := FreeNumerator.e q (s*invN q u)

theorem spin_norm (u q : ℕ) (s : ℤ) : ‖spin u q s‖ = 1 := norm_e ..

theorem invN_coe (hq : 0 < q) (u : ℕ) : (invN q u:ZMod q) = (u:ZMod q)⁻¹ := by
  have : NeZero q := ⟨hq.ne'⟩
  exact ZMod.natCast_zmod_val _

theorem invN_mul (hq : 0 < q) (hc : u.Coprime q) :
    (u:ZMod q)*invN q u = 1 := by
  rw [invN_coe hq,ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime ..).mpr hc)]

theorem spin_replace (hq : 0 < q) (he : (u:ZMod q) = v) (s : ℤ) :
    spin u q s = spin v q s := by
  apply e_eq_of_mod hq
  rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,invN_coe hq,
      invN_coe hq,he]

theorem invN_fraction (hq : 0 < q)
    (he : (u:ZMod q)*s = a) (hp : (p*u).Coprime q) :
    (s:ZMod q) = (p:ZMod q)*(a:ZMod q)*invN q (p*u) := by
  have hh := invN_mul hq hp
  rw [Nat.cast_mul] at hh
  rw [← he]
  calc
    _ = (s:ZMod q)*((p:ZMod q)*u*invN q (p*u)) := by rw [hh,mul_one]
    _ = _ := by ring

theorem spin_crt (hp : 0 < p) (hq : 0 < q)
    (h₁ : (q*u).Coprime p) (h₂ : (p*v).Coprime q)
    (hl : (u:ZMod p)*s = a) (hr : (v:ZMod q)*s = s') (s₁ : ℤ) :
    FreeNumerator.e (p*q) (s₁*s) = spin (q*u) p (s₁*a) * spin (p*v) q (s₁*s') := by
  have hh := (Nat.coprime_mul_iff_left.mp h₂).1
  have he := invN_fraction hp hl h₁
  have he' := invN_fraction hq hr h₂
  unfold spin
  conv_rhs =>
    lhs
    rw [← FreeNumerator.e_reduce hq,mul_comm q p]
  conv_rhs =>
    rhs
    rw [← FreeNumerator.e_reduce hp]
  rw [← e_add]
  apply FreeNumerator.e_dvd (Nat.mul_pos hp hq)
  rw [Nat.cast_mul]
  have hi : IsCoprime (p:ℤ) q := by
    rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd,Int.natAbs_natCast,Int.natAbs_natCast]
    exact hh
  apply hi.mul_dvd
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_self,he]
    ring
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_self,he']
  ring

end
end
end Collisions.Marked
