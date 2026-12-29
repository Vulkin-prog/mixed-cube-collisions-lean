module

public import MixedCube.RiRaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Nonconstant frequencies with both raw progression tests -/

namespace Collisions.Rise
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
open Marked (invN invN_mul invN_coe spin spin_norm spin_crt spin_replace phase_motion)
open Progressions (Thin)
variable {σ₀ τ₀ a₀' η₀ : ℤ} {b₀' y₁ y₂ y₃ c₂ c₃ t₄ e₃ q₀ q₁ q₂ : ℕ}
variable {F₀ G₀ U₀ V₀ : ℕ → ℂ} {K₀ L₂ R₁ Y₁ N₂ : ℝ}
open Levels (ppm ppm_pos pulse Regime)
open Progressions (Near)
open Switch (Badge lanes mem_lanes lane_pos spin_ch)
variable {n₀' q₃ : ℕ} {u₄ : ℕ → ℂ}
variable {p₃ : Badge}
open Progressions (mult joined fibers fibers_card joined_le)
open Switch (partOf extracted_le retained)
variable {P₁ P₂ : ℕ → ℕ → Finset ℕ} {u₅ v₅ : ℕ → ℕ → ℂ}
open FreeNumerator (recPhase recPhase_std ng AP)
open FreeNumerator.Kl (coeff coeff_nonneg)
open Progressions (rawTest)
open FreeNumerator.Conduct (chiDelta)
variable {v₁ v₂ v₃ : ℕ × ℕ}
variable {A₅ B₅ C₅ : ℕ → ℕ → ℂ} {π₁ π₂ : ℕ → ℕ → ℕ → ℂ}
namespace Field
variable (h : Field X ε ξ s l' M K L Q E)
include h
theorem aa (he : E₀ ⊆ box E) (hi : Row (span Q M) I)
    (ha : a₁ ≠ 0) (hh : |(a₁:ℝ)| ≤ X^ξ)
    (hg : ∀ k ∈ box K, ‖G₀ k‖ ≤ X^ε) (hv : ∀ l ∈ box L, ‖V₀ l‖ ≤ 1) :
    ‖inner (Q*E) E₀ I a₁ (column (K*L) (join K L G₀ V₀) rawTest)
      (column (K*L) (join K L G₀ V₀) rawTest)‖ ≤ X^(2*s-7*ξ) := by
  have hp := h.product.high.nn
  rw [inner_raw h.dp.le _ _ _ _ _ (column_dep _ _ raw_dep)]
  simp only [raw_progression h.kp.le h.lp.le]
  rw [wide_sum]
  have hb (N : ℝ) (hl : K*L ≤ N) (hu : N ≤ 2*(K*L)) :
      ‖batch N (Q*E) E₀ (join K L G₀ V₀)
        (join K L (fun k => conj (G₀ k)) (fun l => conj (V₀ l))) (progression (K*L))
        (oscillation I a₁)‖ ≤ X^(2*s-8*ξ) := by
    refine h.main_square hl hu he hi ha hh ?_
      (fun k hk => by simpa using hg k hk) (fun l hl => by simpa using hv l hl)
    intro n hn
    obtain ⟨hl',hu'⟩ := (mem_box (hp.trans hl)).mp hn
    exact h.normal hg hv n (wide_sub hp ((mem_wide hp).mpr ⟨hl.trans_lt hl',by linarith⟩))
  have hs := h.pair (h.pow (2*s-8*ξ)) (h.pow (2*s-8*ξ))
  have hr : K*L ≤ 2*(K*L) := by linarith
  exact (norm_add_le ..).trans ((add_le_add (hb _ le_rfl hr) (hb _ hr le_rfl)).trans
    (hs.weaken h.one (by rw [max_self];linarith [h.weak])).le)

end Field

end
end
end Collisions.Rise
