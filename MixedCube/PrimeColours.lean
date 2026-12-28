module

public import MixedCube.PacketProduct
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.ETwo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Separating prime supports by the finite colour average -/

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

open TwinSwitch.ETwo (primeColorWeight primeColorWeight_le_card sum_coprime_eq_color_average
  two_pow_primeFactors_card_le_divisors_card coprime_of_primeColorWeight_ne_zero)

private theorem weight_tau (I : Finset ℕ) (f : I → Bool) (hb : 0 < b) (hc : 0 < c) :
    (primeColorWeight I f b c:ℝ) ≤ tau b * tau c := by
  have he := primeColorWeight_le_card I f b c
  rw [pow_add] at he
  unfold tau
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr (he.trans (Nat.mul_le_mul (two_pow_primeFactors_card_le_divisors_card hb.ne')
    (two_pow_primeFactors_card_le_divisors_card hc.ne')))

theorem color_average {b c : ι → ℕ} (f : ι → ℂ)
    (hb : ∀ i ∈ E, 0 < b i) (hc : ∀ i ∈ E, 0 < c i)
    (hu : ∀ i ∈ E, (b i).Coprime (c i)) (ht : ∀ i ∈ E, tau (b i)*tau (c i) ≤ Z)
    (hg : ∀ T ⊆ E, (∀ i ∈ T, ∀ j ∈ T, (b i).Coprime (c j)) →
      ∀ w : ι → ℂ, (∀ i ∈ T, ‖w i‖ ≤ Z) → ‖∑ i ∈ T, w i * f i‖ ≤ B) :
    ‖∑ i ∈ E, f i‖ ≤ B := by
  let I := E.biUnion fun i => (b i).primeFactors
  have hi : ∀ i ∈ E, (b i).primeFactors ⊆ I :=
    fun i hi _ hp => mem_biUnion.mpr ⟨i,hi,hp⟩
  have he := sum_coprime_eq_color_average E I b c f (fun i hi => (hb i hi).ne')
    (fun i hi => (hc i hi).ne') hi
  rw [filter_true_of_mem hu] at he
  have hp : 0 < (Fintype.card (I → Bool):ℝ) := by exact_mod_cast Fintype.card_pos
  rw [he,norm_div,Complex.norm_natCast,div_le_iff₀ hp,mul_comm]
  refine (norm_sum_le ..).trans ((sum_le_sum (g:=fun _ => B) ?_).trans_eq
    (by rw [sum_const,nsmul_eq_mul,card_univ]))
  intro χ _
  let w (i : ι) := primeColorWeight I χ (b i) (c i)
  let T := E.filter (fun i => w i ≠ 0)
  have he' : (∑ i ∈ T, (w i:ℂ)*f i) = ∑ i ∈ E, (w i:ℂ)*f i := by
    refine sum_subset (filter_subset _ _) fun i h₁ h₂ => ?_
    have hw : w i = 0 := by_contra fun hh => h₂ (mem_filter.mpr ⟨h₁,hh⟩)
    simp [hw]
  rw [← he']
  refine hg T (filter_subset _ _) ?_ (fun i => w i) ?_
  · intro i hi' j hj'
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi'
    obtain ⟨h₃,h₄⟩ := mem_filter.mp hj'
    exact coprime_of_primeColorWeight_ne_zero (hb _ h₁).ne' (hc _ h₃).ne' (hi _ h₁) h₂ h₄
  intro i hi'
  have hj := (mem_filter.mp hi').1
  rw [Complex.norm_natCast]
  exact (weight_tau I χ (hb _ hj) (hc _ hj)).trans (ht i hj)

end
end
end Collisions.Marked
