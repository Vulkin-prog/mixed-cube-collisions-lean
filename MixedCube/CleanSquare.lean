module

public import MixedCube.TotalProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Reduction to active pairs and the centred bare congruence -/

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

def focus (a : ℤ) (I : Finset ℕ) (N W : ℝ) :=
  (onGrid I N W).filter fun z => clean N W z.2 ∧ detect a z ≠ 0

def focused (P : Test) (a : ℤ) (I : Finset ℕ) (N W : ℝ) (c : Quad → ℂ) :=
  ∑ z ∈ focus a I N W, c z * core P a z

theorem weighted_sum {s : Finset κ} (c f : κ → ℂ) (hc : ∀ i ∈ s, ‖c i‖ ≤ A)
    (ha : 0 ≤ A) (hf : ∑ i ∈ s, ‖f i‖ ≤ B) :
    ‖∑ i ∈ s, c i * f i‖ ≤ A*B := by
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hf ha))
  rw [mul_sum]
  exact sum_le_sum fun i hi => by rw [norm_mul];exact mul_le_mul_of_nonneg_right (hc i hi) (norm_nonneg _)

theorem clean_sub (P : Test) (a : ℤ) (I : Finset ℕ) (N W : ℝ) (c : Quad → ℂ) :
    (∑ z ∈ onGrid I N W, c z * core P a z) - focused P a I N W c =
      ∑ z ∈ (onGrid I N W).filter (fun z => ¬ clean N W z.2), c z * core P a z := by
  have he : focused P a I N W c = ∑ z ∈ (onGrid I N W).filter
      (fun z => clean N W z.2), c z * core P a z := by
    refine sum_subset ?_ ?_
    · intro z hz
      obtain ⟨hi,hj,_⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hi,hj⟩
    intro z hz hz'
    obtain ⟨hi,hj⟩ := mem_filter.mp hz
    have hh : detect a z = 0 := by_contra fun hn => hz' (mem_filter.mpr ⟨hi,hj,hn⟩)
    rw [core,hh,map_zero,mul_zero]
  rw [he,sub_eq_iff_eq_add',sum_filter_add_sum_filter_not]

variable (h : Dyad a I Q N W Z)
include h

theorem Dyad.cleaned (hE : E.Nonempty) (ht : OnBlocks a N Z E b₀ k)
    (hc : ∀ i ∈ grid I N, ‖c₀ i‖ ≤ A) (ha : 0 ≤ A) :
    ‖(∑ z ∈ onGrid I N W, c₀ z * core (blocks E b₀ k) a z) -
      focused (blocks E b₀ k) a I N W c₀‖ ≤ A*(60*k*Z^3*N^2/W) := by
  rw [clean_sub]
  refine weighted_sum _ _ (fun z hz => hc z (mem_filter.mp (mem_filter.mp hz).1).1) ha
    (le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)) (h.dirty_cost hE ht))
  intro z hz
  obtain ⟨hi,hj⟩ := mem_filter.mp hz
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hi).1
  exact mem_product.mpr ⟨h₁,mem_filter.mpr ⟨h₂,hj⟩⟩

theorem Dyad.compare (hE : E.Nonempty) (ht : OnBlocks a N Z E b₀ k)
    (hc : ∀ i ∈ grid I N, ‖c₀ i‖ ≤ A) (ha : 0 ≤ A) (hq : Z^4*W ≤ Q) :
    ‖∑ z ∈ grid I N, c₀ z * blocks E b₀ k (del a W z)‖ ≤
      ‖focused (blocks E b₀ k) a I N W c₀‖ + A*(60*k*Z^3*N^2/W) +
      A*(48*Z^4*W*Q*N^2) + A*(k*(36 * Z^7 * N^2 / W)) := by
  have hi := h.cleaned hE ht hc ha
  have hj := h.rem_all hq (P:=blocks E b₀ k) (fun _ _ => blocks_budget E b₀ k)
  have hl := weighted_sum c₀ _ (fun z hz => hc z (mem_filter.mp hz).1) ha hj
  have hm := weighted_sum c₀ _ (fun z hz => hc z (mem_filter.mp hz).1) ha (h.off_blocks hE ht)
  let f (z : Quad) := c₀ z * blocks E b₀ k (del a W z)
  have he : ∑ z ∈ grid I N, f z = ∑ z ∈ onGrid I N W, f z + ∑ z ∈ Marked.off I N W, f z := by
    simpa only [onGrid,Marked.off,not_le] using (sum_filter_add_sum_filter_not (grid I N)
      (fun z => (z.1.1.gcd z.1.2:ℝ) ≤ W) f).symm
  rw [he]
  refine (norm_add_le ..).trans (add_le_add ?_ hm)
  simp only [mul_sub,sum_sub_distrib] at hl
  rw [norm_sub_rev] at hl hi
  exact (norm_le_norm_add_norm_sub _ _).trans
    (add_le_add ((norm_le_norm_add_norm_sub _ _).trans (add_le_add le_rfl hi)) hl)

end
end
end Collisions.Marked
