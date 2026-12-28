module

public import MixedCube.SpectralMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Restricting a spectral block to an arbitrary subset -/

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

def bin (U V T : ℝ) (neg : Bool) :=
  interval U ×ˢ interval V ×ˢ (interval T).image (signed neg)

theorem signed_injective (neg : Bool) : Function.Injective (signed neg) := by
  intro i j he
  cases neg <;> simpa [signed] using he

theorem bin_sum {F : Type*} [AddCommMonoid F] (f : Mode → F) :
    ∑ y ∈ bin U V T neg, f y =
      ∑ u ∈ interval U, ∑ v ∈ interval V, ∑ k ∈ interval T, f (u,v,signed neg k) := by
  simp only [bin,sum_product,sum_image (signed_injective neg).injOn]

theorem Spectral.apply (h : Spectral X Z R ψ₀)
    (hu : 2 ≤ U) (hv : 1 ≤ V) (ht : 1 ≤ T) (hU : U ≤ X) (hV : V ≤ X)
    (hT : T ≤ X^(4/5:ℝ)) (hi : Ω ⊆ bin U V T neg) (A : Mode → ℂ) :
    ‖∑ y ∈ Ω, A y * response R ψ₀ y‖^2 ≤
      Z * ks U V T R * ∑ y ∈ Ω, ‖A y‖^2 := by
  let B (y : Mode) := if y ∈ Ω then A y else 0
  have he : ∑ y ∈ Ω, A y * response R ψ₀ y =
      ∑ y ∈ bin U V T neg, B y * response R ψ₀ y := by
    refine Eq.trans (sum_congr rfl fun y hy => ?_) (sum_subset hi
      (fun y _ hy => by rw [show B y = 0 from ite_eq_right hy,zero_mul]))
    rw [show B y = A y from ite_eq_left hy]
  have he' : ∑ y ∈ Ω, ‖A y‖^2 = ∑ y ∈ bin U V T neg, ‖B y‖^2 := by
    refine Eq.trans (sum_congr rfl fun y hy => ?_) (sum_subset hi
      (fun y _ hy => by rw [show B y = 0 from ite_eq_right hy,norm_zero];norm_num))
    rw [show B y = A y from ite_eq_left hy]
  rw [he,he',bin_sum,bin_sum]
  exact h.estimate _ _ _ hu hv ht hU hV hT neg (fun u v s => B (u,v,s))

theorem MassData.window (h : MassData τ a N W Z n Atoms) (hf : ∀ y ∈ Atoms, ‖f₀ y‖ ≤ Z^4)
    (hs : Spectral X Z R ψ₀) (hr : 0 ≤ R)
    (hu : 2 ≤ U) (hv : 1 ≤ V) (ht : 1 ≤ T) (hU : U ≤ X) (hV : V ≤ X)
    (hT : T ≤ X^(4/5:ℝ)) (hi : Ω ⊆ bin U V T neg)
    (hks : ks U V T R ≤ A) :
    ‖∑ y ∈ Ω, amplitude τ a Atoms f₀ y * response R ψ₀ y‖^2 ≤
      Z * A * (96*Z^20*N^4*(n:ℝ)^2) := by
  have hz := zero_lt_one.trans_le h.z
  have he := ks_pos (by linarith : 0 ≤ U) (by linarith : 0 ≤ V) (by linarith : 0 ≤ T) hr
  have ha := he.trans hks
  exact (hs.apply hu hv ht hU hV hT hi _).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hks hz.le) (h.amp_energy hf Ω) (by positivity) (by positivity))

end
end
end Collisions.Marked
