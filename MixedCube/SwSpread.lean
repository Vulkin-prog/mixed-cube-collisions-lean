module

public import MixedCube.SwFirstPower
public import MixedCube.TripleCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Separating the moving endpoints after switching -/

namespace Collisions.Switch
open Finset Real Filter Complements Sampling.Cubes Amplification
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open Progressions (Ambient Between)
open FreeNumerator (Segment Logs phase box upto cover cover_mem cover_pos mem_box circ
  phase_add phase_sub phase_neg phase_norm phase_nat_mul e_add e_sub e_neg e_std e_eq_of_mod e_zero norm_e ch)
open Complements.Central (tau Cover)
open Levels (Row)
variable {ι κ μ : Type*} {S T S₀ : Finset ι} {I J R₀ : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z : ℝ}
    {q r c d v u w p i j k l m n b g e f a o : ℕ} {a₁ a₂ k₁ k₂ o₁ o₂ : ℤ}
    {i₁ i₂ d₁ d₂ n₁ n₂ l₁ l₂ t₁ t₂ e₁ e₂ b₁ b₂ : ℕ}
    {α β : ℕ → ℂ} {f₀ : ι → ℕ} {a₀ : ι → ℂ} {p₁ p₂ : ℕ × ℕ} {S₂ S₃ : Finset (ℕ × ℕ)}
    {x₀ y₀ : (ZMod q)ˣ} {z₀ : ZMod q}
open Pairs (peak peak_near peak_nonneg)
open FreeNumerator (ch_std ch_int ch_add ch_sub ch_zero ch_norm ch_neg)
variable {e₀ v₀ u₀ w₀ d₀ m₀ n₀ j₀ r₀ l₀ : ℕ} {a₃ a₄ : ℤ}
variable {i₀ b₀ p₀ u₁ u₂ k₀ c₀ t₀ : ℕ} {a₅ o₃ : ℤ}
open Levels (Scope Survey JRange DenRange Bench Crossing Regime Budget ppm step pulse jHigh
  ppm_pos ppm_small kernel klo active active_iff weight cutoff weight_nn weight_dyad freq rational
  duet duet_one chord sum_price)
open Erdos287
variable {s₁ s₂ s₃ t₃ γ θ₀ ξ₀ h₀ z₁ σ ρ Y₀ N₁ P₀ Q₀ L₀ M₀ : ℝ}
variable {I₁ I₂ : Finset ℕ} {l' z' : ℝ} {k₃ k₄ : ℤ} {minus : Bool}
variable {A₀ : ℕ × ℕ → ℂ} {χ₀ : ℕ → ℕ → ℂ}
variable {E₀ L₁ : Finset ℕ}
variable {S₄ : ℕ → Finset (ℕ × ℕ)} {A₄ : ℕ → ℕ × ℕ → ℂ}
variable {J₄ : ℕ → ℕ → ℕ → Finset ℕ}

open PrimeVariance.Sift (modulus)
open Projection (tick tick_norm intervalWeight interval_expansion interval_weight cut_cost)

theorem row_interval (hi : Row H I) : ∃ J : ℕ × ℕ, I = Ioc J.1 J.2 := by
  rcases I.eq_empty_or_nonempty with h|h
  · exact ⟨(0,0),by simp [h]⟩
  have hm := min'_mem I h
  have hl := hi.pos _ hm
  refine ⟨(I.min' h-1,I.max' h),?_⟩
  ext i
  simp only [mem_Ioc]
  exact ⟨fun h' => ⟨by have := min'_le I i h';omega,le_max' I i h'⟩,fun h' =>
    hi.convex _ hm _ (max'_mem I h) i (by omega) h'.2⟩

def spread (X : ℝ) (u : ZMod (modulus X)) (A : ℕ × ℕ → ℂ) (p : ℕ × ℕ) :=
  tick X u p.2 * (tick X u 1 * tick X u 1) * A p

theorem spread_norm (X : ℝ) (u : ZMod (modulus X)) (A : ℕ × ℕ → ℂ) (p : ℕ × ℕ) :
    ‖spread X u A p‖ = ‖A p‖ := by simp only [spread,norm_mul,tick_norm,one_mul]

def clipped (I J : Finset ℕ) (S : Finset (ℕ × ℕ)) (A : ℕ × ℕ → ℂ) (b w r : ℕ)
    (o a t : ℤ) (c k : ℕ) :=
  ∑ p ∈ S, if p.2 ∈ J then A p * row I b w r c k o a t p else 0

theorem spread_le (hx : 1 ≤ X) (hp : ∀ p ∈ S₂, 0 < p.2 ∧ (p.2:ℝ) ≤ X)
    (hj : Row H J) (I : Finset ℕ) (A : ℕ × ℕ → ℂ) (b w r : ℕ) (o a t : ℤ) (c k : ℕ) :
    ‖clipped I J S₂ A b w r o a t c k‖ ≤ ∑ u : ZMod (modulus X),
      (2*FreeNumerator.Cut.weight u) * ‖piece I S₂ (spread X u A) b w r o a t c k‖ := by
  obtain ⟨M,rfl⟩ := row_interval hj
  have he : clipped I (Ioc M.1 M.2) S₂ A b w r o a t c k =
      ∑ u : ZMod (modulus X), intervalWeight X M u * piece I S₂ (spread X u A) b w r o a t c k := by
    simp only [clipped,piece,mul_sum]
    rw [sum_comm (s:=univ)]
    refine sum_congr rfl fun p hh => ?_
    have ht := interval_expansion (hp p hh).1 (by decide : 0 < 1) (by decide : 0 < 1)
      (by simpa using (hp p hh).2 : ((p.2*1*1:ℕ):ℝ) ≤ X) M
    simp only [mul_one] at ht
    have hh' (x : ℂ) : (if p.2 ∈ Ioc M.1 M.2 then x else 0) =
        (if p.2 ∈ Ioc M.1 M.2 then (1:ℂ) else 0)*x := by split <;> simp
    rw [hh',ht,sum_mul]
    exact sum_congr rfl fun u _ => by unfold spread;ring
  rw [he]
  refine (norm_sum_le ..).trans (sum_le_sum fun u _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (interval_weight hx M u) (norm_nonneg _)

end
end
end Collisions.Switch
