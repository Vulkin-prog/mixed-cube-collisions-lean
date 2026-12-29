module

public import MixedCube.RiBothLow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # All nonzero frequencies of the square after centering -/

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

def remainder (P W : ℝ) (α : ℕ → ℂ) := column P α rawTest - column P α (low W)

theorem remainder_eq (hb : b.Coprime d) (P W : ℝ) (α : ℕ → ℂ) :
    remainder P W α d b = ∑ n ∈ wide P, α n * chiDelta W d b n := by
  simp only [remainder,Pi.sub_apply,column,low,ite_eq_left hb,Marked.low,mul_sub,sum_sub_distrib,
    sub_sub_cancel]

namespace Field
variable (h : Field X ε ξ s l' M K L Q E)
include h

theorem off (he : E₀ ⊆ box E) (hi : Row (span Q M) I)
    (ha : a₁ ≠ 0) (hh : |(a₁:ℝ)| ≤ X^ξ)
    (hg : ∀ k ∈ box K, ‖G₀ k‖ ≤ X^ε) (hv : ∀ l ∈ box L, ‖V₀ l‖ ≤ 1) :
    let R := remainder (K*L) (X^ξ) (join K L G₀ V₀)
    ‖inner (Q*E) E₀ I a₁ R R‖ ≤ X^(2*s-6*ξ) := by
  let α := join K L G₀ V₀
  let A := column (K*L) α rawTest
  let B := column (K*L) α (low (X^ξ))
  change ‖inner (Q*E) E₀ I a₁ (A-B) (A-B)‖ ≤ _
  have hm : |((-a₁:ℤ):ℝ)| ≤ X^ξ := by rw [Int.cast_neg,abs_neg];exact hh
  have hc : ‖inner (Q*E) E₀ I a₁ B A‖ ≤ X^(2*s-1/50) := by
    rw [inner_flip,Complex.norm_conj]
    exact h.merged he hi (neg_ne_zero.mpr ha) hm hg hv (Or.inl rfl)
  have hl := h.merged he hi ha hh hg hv (Or.inl rfl)
  have hr := h.merged he hi ha hh hg hv (Or.inr rfl)
  rw [inner_open]
  refine (norm_sub_le ..).trans ((add_le_add
    ((norm_sub_le ..).trans (add_le_add (h.aa he hi ha hh hg hv) hl))
    ((norm_sub_le ..).trans (add_le_add hc hr))).trans ?_)
  have hu := h.pair (h.pow (2*s-7*ξ)) (h.pow (2*s-1/50))
  have hv := h.pair (h.pow (2*s-1/50)) (h.pow (2*s-1/50))
  exact ((h.pair hu hv).weaken h.one (by
    rw [max_self,max_eq_left (by linarith [h.little] : 2*s-1/50 ≤ 2*s-7*ξ),
      max_eq_left (by linarith [h.little])]
    linarith [h.five,h.pos])).le

end Field

end
end
end Collisions.Rise
