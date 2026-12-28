module

public import MixedCube.RefinedEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The spectral coefficients and their squared mass -/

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

def spectra (τ : Tag) (a : ℤ) (S : Finset Atom) :=
  (live τ a S).image (mode τ a)

def amplitude (τ : Tag) (a : ℤ) (S : Finset Atom) (f : Atom → ℂ) (m : Mode) :=
  ∑ p ∈ bucket (pairedAtoms S) (mode τ a) m, pairWeight f p

theorem live_group (τ : Tag) (a : ℤ) (S : Finset Atom) (f : Atom → ℂ) (R : ℝ) (ψ : ℕ → ℝ) :
    responseSum a τ (live τ a S) f R ψ =
      ∑ m ∈ spectra τ a S, amplitude τ a S f m * response R ψ m := by
  have hh : ∀ p ∈ live τ a S, mode τ a p ∈ spectra τ a S := fun p hp => mem_image_of_mem _ hp
  unfold responseSum
  rw [← sum_fiberwise_of_maps_to hh]
  refine sum_congr rfl fun m hm => ?_
  have hn : m.2.2 ≠ 0 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    exact (mem_filter.mp hp).2
  have he : (live τ a S).filter (fun p => mode τ a p = m) =
      bucket (pairedAtoms S) (mode τ a) m := by
    ext p
    rw [mem_filter,live,mem_filter,bucket,mem_filter]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
    change (mode τ a p).2.2 ≠ 0
    rwa [h.2]
  rw [he,amplitude,sum_mul]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

theorem pair_cost (hf : ∀ y ∈ Atoms, ‖f₀ y‖ ≤ Z^4) (hp : p₁ ∈ pairedAtoms Atoms) :
    ‖pairWeight f₀ p₁‖ ≤ Z^8 := by
  rw [pairWeight,norm_mul,Complex.norm_conj,show Z^8 = Z^4 * Z^4 by ring]
  exact mul_le_mul (hf _ (mem_product.mp hp).1) (hf _ (mem_product.mp hp).2)
    (norm_nonneg _) (by positivity)

theorem MassData.amp_energy (h : MassData τ a N W Z n Atoms) (hf : ∀ y ∈ Atoms, ‖f₀ y‖ ≤ Z^4)
    (S : Finset Mode) :
    ∑ y ∈ S, ‖amplitude τ a Atoms f₀ y‖^2 ≤ 96*Z^20*N^4*(n:ℝ)^2 := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (h.energy_bound S)
    (show 0 ≤ (Z^8)^2 by positivity)).trans_eq (by ring))
  rw [sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  exact (norm_sum_le_of_le _ (fun p hp => pair_cost hf (mem_filter.mp hp).1)).trans_eq
    (by rw [sum_const,nsmul_eq_mul];rfl)

end
end
end Collisions.Marked
