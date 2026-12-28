module

public import MixedCube.SpectralBandsDI
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Summing spectral blocks without an overlap assumption -/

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

theorem partition_sum_sq {S : Finset κ} (f : ι → ℂ) (A : κ → Finset ι)
    (hc : 0 ≤ B) (h : ∀ i ∈ E, ∃ s ∈ S, i ∈ A s)
    (hp : ∀ s ∈ S, ∀ T ⊆ A s, ‖∑ i ∈ T, f i‖^2 ≤ B) :
    ‖∑ i ∈ E, f i‖^2 ≤ (S.card:ℝ)^2*B := by
  by_cases he : E.Nonempty
  · obtain ⟨i,hi⟩ := he
    obtain ⟨s,hs,_⟩ := h i hi
    have hh : ∀ i, ∃ s ∈ S, i ∈ E → i ∈ A s := by
      intro i
      by_cases hi : i ∈ E
      · obtain ⟨s,hs,hh⟩ := h i hi
        exact ⟨s,hs,fun _ => hh⟩
      exact ⟨s,hs,fun h => (hi h).elim⟩
    choose p h₁ h₂ using hh
    rw [← sum_fiberwise_of_maps_to (fun i (_ : i ∈ E) => h₁ i)]
    have hi (s : κ) (hs : s ∈ S) : ‖∑ i ∈ E with p i = s, f i‖ ≤ Real.sqrt B := by
      refine (Real.le_sqrt (norm_nonneg _) hc).mpr (hp s hs _ ?_)
      intro i hi
      obtain ⟨hii,rfl⟩ := mem_filter.mp hi
      exact h₂ i hii
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le_of_le S hi) 2).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,mul_pow,Real.sq_sqrt hc]
  rw [not_nonempty_iff_eq_empty.mp he,sum_empty,norm_zero]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
  positivity

theorem MassData.all_panels (h : MassData τ a N W Z n Atoms) (hf : ∀ y ∈ Atoms, ‖f₀ y‖ ≤ Z^4)
    (hs : Spectral X Z R ψ₀) (hb : BoxSize X Q R L H) (hl : 2 ≤ L^2)
    (hx : Logs X Z) (hp : 1 ≤ X) (hw : ∀ m ∈ Ω, Fits L H m) :
    ‖∑ y ∈ Ω, amplitude τ a Atoms f₀ y * response R ψ₀ y‖^2 ≤
      3072*Z^27*Q^3*H*L^5*N^4*(n:ℝ)^2 := by
  let B := Z * (8*Q^3*H*L^5) * (96*Z^20*N^4*(n:ℝ)^2)
  have hz := zero_lt_one.trans_le h.z
  have hh := zero_lt_one.trans_le hb.cap
  have he := zero_lt_one.trans_le hb.base
  have hr := zero_lt_one.trans_le hb.one
  have hq := hr.trans_le hb.high
  have hc : 0 ≤ B := by unfold B;positivity
  refine (partition_sum_sq _ panel hc (fun i hi => (hw i hi).slices) ?_).trans ?_
  · intro j hj S hS
    simp only [slices,mem_product] at hj
    have hu := max_le hl (mem_filter.mp hj.1).2.2.le
    have hv := max_le ((by norm_num : (1:ℝ) ≤ 2).trans hl) (mem_filter.mp hj.2.1).2.2.le
    have ht := max_le (one_le_mul_of_one_le_of_one_le hb.cap (one_le_pow₀ hb.base (n:=4)))
      (mem_filter.mp hj.2.2.1).2.2.le
    exact h.window hf hs hr.le (le_max_left ..) (le_max_left ..) (le_max_left ..)
      (hu.trans hb.upper) (hv.trans hb.upper) (ht.trans hb.fourth) hS
      (price_ks hb.base hb.cap hr.le hb.high hb.cube (le_max_left ..)
        (le_max_left ..) (le_max_left ..) hu hv ht)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (hb.count hx hp) 2) hc).trans_eq (by unfold B;ring)

end
end
end Collisions.Marked
