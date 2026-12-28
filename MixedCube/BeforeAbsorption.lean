module

public import MixedCube.UniformPackets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Numerical budget of Fourier inversion and the small phase -/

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
open FreeNumerator (cover cover_mem cover_pos)

theorem price_depth (hM : 0 < M) (hQ : 0 < Q) (hW : 1 ≤ W) (hD : 1 ≤ D)
    (hn : (n:ℝ)*M ≤ Q^2*D) :
    3*depth M W Q + 2*n*(96*depth M W Q^2) ≤ 195*D*W^2*M/Q^2 := by
  have hw := zero_lt_one.trans_le hW
  have h₁ : 3*depth M W Q ≤ 3*D*W^2*M/Q^2 := by
    unfold depth
    field_simp
    linarith [one_le_mul_of_one_le_of_one_le hD hW]
  have h₂ : 2*n*(96*depth M W Q^2) ≤ 192*D*W^2*M/Q^2 := by
    unfold depth
    field_simp
    linarith
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem price_raw (hN : 0 < N) (_hQ : 0 < Q) (hW : 1 ≤ W) (hD : 1 ≤ D)
    (hn : (n:ℝ) ≤ H*N) (ht : 256*Z^2*H^2*N*D^3 ≤ Q^2) :
    rawBudget Q N W Z D n ≤ 2*W^11*(Q^2*N^2/D^3) := by
  have hw := zero_lt_one.trans_le hW
  have hd := zero_lt_one.trans_le hD
  have he : 256*Z^2*(n:ℝ)^2*W^2*N ≤ W^11*(Q^2*N^2/D^3) := by
    calc
      _ ≤ 256*Z^2*(H*N)^2*W^2*N := by gcongr
      _ ≤ _ := by
        field_simp
        have hc := one_le_pow₀ hW (n:=9)
        linarith [le_mul_of_one_le_left (sq_nonneg Q) hc]
  unfold rawBudget
  linarith only [he]

theorem price_cutoff (hM : 0 < M) (hN : 0 < N) (hQ : 0 < Q) (hW : 1 ≤ W) (hD : 1 ≤ D)
    (hn : (n:ℝ) ≤ H*N) (ht : 256*Z^2*H^2*N*D^3 ≤ Q^2) (hm : (n:ℝ)*M ≤ Q^2*D)
    (hd : 780*W^14 ≤ D^2) :
    (3*depth M W Q + 2*n*(96*depth M W Q^2))*rawBudget Q N W Z D n ≤ M*N^2/W/2 := by
  have hw := zero_lt_one.trans_le hW
  have hp := zero_lt_one.trans_le hD
  have hz : 0 ≤ rawBudget Q N W Z D n := by unfold rawBudget;positivity
  refine (mul_le_mul (price_depth hM hQ hW hD hm) (price_raw hN hQ hW hD hn ht) hz
    (by positivity)).trans ?_
  field_simp
  linarith only [hd]

theorem price_shift (hM : 0 < M) (hN : 0 < N) (hW : 1 ≤ W) (hp : 0 < Y)
    (hk : (k:ℝ) ≤ 3*M) (ht : 96*Z^2*Q^2*W ≤ Y^j) :
    Z^2 * ((2*Q)^2 * (2*N)^2 * (Y⁻¹^j * k)) ≤ M*N^2/W/2 := by
  have hw := zero_lt_one.trans_le hW
  refine le_trans (b:=Z^2 * ((2*Q)^2 * (2*N)^2 * (Y⁻¹^j * (3*M)))) (by gcongr) ?_
  rw [inv_pow]
  field_simp
  linarith only [ht]

end
end
end Collisions.Marked
