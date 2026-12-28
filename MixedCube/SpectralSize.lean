module

public import MixedCube.SpectralWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A polynomial bound for the corrected spectral cost -/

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
variable {c₃ c₄ : (Atom × Atom) × (Atom × Atom)}
variable {neg : Bool} {A₀ : Mode → ℂ}

theorem price_ks (hL : 1 ≤ L) (hJ : 1 ≤ H) (hR : 0 ≤ R) (hQ : R ≤ Q) (hLQ : L^3 ≤ Q)
    (hu : 2 ≤ U) (hv : 1 ≤ V) (ht : 1 ≤ T)
    (hU : U ≤ L^2) (hV : V ≤ L^2) (hT : T ≤ H*L^4) :
    ks U V T R ≤ 8*Q^3*H*L^5 := by
  have hp := zero_lt_one.trans_le hL
  have hh := zero_lt_one.trans_le hJ
  have hq := hR.trans hQ
  have hu' : 0 ≤ U := by linarith
  have hv' : 0 ≤ V := by linarith
  have ht' : 0 ≤ T := by linarith
  have hprod : U*V+T ≤ 2*H*L^4 := by
    have hc : U*V ≤ L^4 := (mul_le_mul hU hV hv' (by positivity)).trans_eq (by ring)
    linarith [le_mul_of_one_le_left (show 0 ≤ L^4 by positivity) hJ]
  have hsum : R + R*U ≤ 2*Q*L^2 := by
    have hc := one_le_pow₀ hL (n:=2)
    linarith [mul_le_mul hQ hU hu' hq,le_mul_of_one_le_right hq hc]
  have hs : Real.sqrt ((U*V+T)*U) ≤ 2*H*L^3 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    refine (mul_le_mul hprod hU hu' (by positivity)).trans ?_
    have he := mul_le_mul_of_nonneg_right (show 2*H ≤ 4*H^2 by nlinarith)
      (show 0 ≤ L^6 by positivity)
    linarith only [he]
  have hm := pow_le_pow_right₀ hL (show 1 ≤ 3 by decide)
  rw [pow_one] at hm
  let C := Q^3*H*L^5
  have h₁ : R*V*(U*V+T)*(R+R*U) ≤ 4*C := by
    calc
      _ ≤ Q*L^2*(2*H*L^4)*(2*Q*L^2) := by gcongr
      _ ≤ _ := by
        unfold C
        linarith only [mul_le_mul_of_nonneg_left hLQ (show 0 ≤ Q^2*H*L^5 by positivity)]
  have h₂ : R^2*R*V*Real.sqrt ((U*V+T)*U) ≤ 2*C := by
    calc
      _ ≤ Q^2*Q*L^2*(2*H*L^3) := by gcongr
      _ = _ := by unfold C;ring
  have h₃ : R^2*T*U ≤ C := by
    calc
      _ ≤ Q^2*(H*L^4)*L^2 := by gcongr
      _ ≤ _ := by
        unfold C
        linarith only [mul_le_mul_of_nonneg_left (hm.trans hLQ) (show 0 ≤ Q^2*H*L^5 by positivity)]
  unfold ks
  have hc : 0 ≤ C := by unfold C;positivity
  unfold C at *
  linarith only [h₁,h₂,h₃,hc]

structure BoxSize (X Q R L H : ℝ) : Prop where
  base : 1 ≤ L
  cap : 1 ≤ H
  one : 1 ≤ R
  high : R ≤ Q
  cube : L^3 ≤ Q
  upper : L^2 ≤ X
  fourth : H*L^4 ≤ X^(4/5:ℝ)

end
end
end Collisions.Marked
