module

public import MixedCube.ModInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Splitting the mixed phase over the complete product, with repeated primes -/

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

theorem phase_split (hg : 0 < g) (hr : 0 < r) (ht : 0 < t) (hd : 0 < d) (hb : 0 < b)
    (he : (d:ℤ)*b*m-a = (g:ℤ)*r*s') (s : ℤ) :
    FreeNumerator.e (g*r*t) (s*m) =
      phase ((s:ℝ)*a / (d*b*(g*r*t:ℕ))) * FreeNumerator.e (d*(b*t)) (s*s') := by
  have hn : (d:ℝ)*b*m-a = (g:ℝ)*r*s' := by exact_mod_cast he
  rw [FreeNumerator.e,FreeNumerator.e,← phase_add]
  push_cast
  congr 1
  field_simp
  linear_combination (s:ℝ) * hn

theorem eliminate (hg : 0 < g) (hd : d = v*e)
    (hn : (e:ℤ)*b-c = g*a₁)
    (h₁ : (d:ℤ)*b*m-a = (g:ℤ)*r*s₁)
    (h₂ : (v:ℤ)*c*m-a = (g:ℤ)*t*s₂) :
    (c:ℤ)*r*s₁ = a*a₁ + (b:ℤ)*t*e*s₂ := by
  subst d
  rw [Nat.cast_mul] at h₁
  apply mul_left_cancel₀ (show (g:ℤ) ≠ 0 by positivity)
  linear_combination -(c:ℤ) * h₁ + (e:ℤ)*b * h₂ + a * hn

theorem mixed_phase (hg : 0 < g) (hr : 0 < r) (ht : 0 < t) (hd : 0 < d) (hb : 0 < b)
    (hv : d = v*e) (hn : (e:ℤ)*b-c = g*a₁)
    (h₁ : ok a (g*r) (d*b) m) (h₂ : ok a (g*t) (v*c) m)
    (hc : (b*t*(g*r)).Coprime d) (hx : (d*(c*r)).Coprime (b*t)) (s : ℤ) :
    FreeNumerator.e (g*r*t) (s*m) =
      phase ((s:ℝ)*a / (d*b*(g*r*t:ℕ))) *
      (spin (b*t*(g*r)) d (s*(-a)) * spin (d*(c*r)) (b*t) (s*(a*a₁))) := by
  obtain ⟨s₁,h₁⟩ := h₁
  obtain ⟨s₂,h₂⟩ := h₂
  push_cast at h₁ h₂
  rw [phase_split hg hr ht hd hb h₁]
  congr 1
  refine spin_crt hd (Nat.mul_pos hb ht) hc hx ?_ ?_ _
  · have hh := congrArg (fun z : ℤ => (z:ZMod d)) h₁
    push_cast at hh ⊢
    simpa [ZMod.natCast_self] using hh.symm
  have hh := congrArg (fun z : ℤ => (z:ZMod (b*t))) (eliminate hg hv hn h₁ h₂)
  have hz : (b:ZMod (b*t))*t = 0 := by rw [← Nat.cast_mul,ZMod.natCast_self]
  push_cast at hh ⊢
  simpa [hz] using hh

end
end
end Collisions.Marked
