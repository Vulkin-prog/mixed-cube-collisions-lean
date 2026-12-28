module

public import MixedCube.PacketPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Cost of the small mixed phase and the partition by arithmetic data -/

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

def bill (a : ℤ) (I : Finset ℕ) (N W : ℝ) (τ : Tag) (T : Finset ℤ)
    (b : ℕ × ℕ → ℂ) (c : Quad → ℂ) :=
  ∑ z ∈ packet a I N W τ, b z.1 * ∑ s ∈ T, c z * leading a z s

variable (h : Dyad a I Q N W Z)
include h

theorem Dyad.tiny (ha : |(a:ℝ)| ≤ W) (hc : ∀ i ∈ grid I N, ‖c₀ i‖ ≤ Z^2)
    (ht : T₁ ⊆ band n) (hl : ∀ z ∈ focus a I N W, ‖Λ₀ z.1‖ ≤ 1) :
    ‖(∑ z ∈ focus a I N W, Λ₀ z.1 * ∑ s ∈ T₁, c₀ z * bare a z s) -
      ∑ z ∈ focus a I N W, Λ₀ z.1 * ∑ s ∈ T₁, c₀ z * leading a z s‖ ≤
      256*Z^2*(n:ℝ)^2*W^2*N := by
  have hn := h.np
  have hw := h.wp
  have hp := h.qp
  have hs : (T₁.card:ℝ) ≤ 2*n := by exact_mod_cast ((card_le_card ht).trans_eq (band_card n))
  have hi := (Nat.cast_le.mpr (card_le_card (focus_sub (a:=a) (W:=W)))).trans h.grid_card
  simp only [← sum_sub_distrib,← mul_sub]
  let R := 8*n*W^2/(N*Q^2)
  have hr : 0 ≤ R := by unfold R;positivity
  refine (norm_sum_le ..).trans ((sum_le_sum (g:=fun _ => 2*n*(Z^2*R)) ?_).trans ?_)
  · intro z hz
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hl _ hz)).trans
      ((norm_sum_le ..).trans ((sum_le_sum (g:=fun _ => Z^2*R) ?_).trans ?_))
    · intro s hs
      rw [norm_mul]
      exact mul_le_mul (hc _ (focus_sub hz)) (h.phase_error ha hz (ht hs)) (norm_nonneg _)
        (sq_nonneg _)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hi (by positivity)).trans_eq (by unfold R;field_simp;ring)

theorem Dyad.control_bills (ha : |(a:ℝ)| ≤ W) (hc : ∀ i ∈ grid I N, ‖c₀ i‖ ≤ Z^2)
    (hb : 0 ≤ B)
    (he : ∀ τ ∈ tags a I N W, ∀ T ⊆ band n, ∀ Λ₀ : ℕ × ℕ → ℂ,
      (∀ z ∈ focus a I N W, ‖Λ₀ z.1‖ ≤ 1) → ‖bill a I N W τ T Λ₀ c₀‖ ≤ B) :
    control a I N W c₀ n (W^11 * B + 256*Z^2*(n:ℝ)^2*W^2*N) := by
  intro T ht b hl
  have hh := h.tiny ha hc ht hl
  rw [norm_sub_rev] at hh
  refine (norm_le_norm_add_norm_sub _ _).trans (add_le_add ?_ hh)
  have he' : ∀ z ∈ focus a I N W, tag z ∈ tags a I N W :=
    fun _ hz => mem_image_of_mem _ hz
  rw [← sum_fiberwise_of_maps_to he']
  refine (norm_sum_le_of_le _ (fun τ hτ => he τ hτ T ht b hl)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right h.tags_bound hb

end
end
end Collisions.Marked
