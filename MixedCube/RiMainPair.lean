module

public import MixedCube.RiSlab
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The retained contribution at the true length of the initial interval -/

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
namespace Field
variable (h : Field X ε ξ s l' M K L Q E)
include h
theorem deck (hn : K*L ≤ N) (hn' : N ≤ 2*(K*L)) (hp : p₃.OK (X^(30*ξ)))
    (ha : a₁ ≠ 0) (hh : |(a₁:ℝ)| ≤ X^ξ) :
    Switch.Deck X ε ξ s l' (N/p₃.baseD) (K/p₃.i) (L/p₃.j)
      (extent K L Q E) (span Q M) E p₃.baseD p₃.j (p₃.dir*a₁) := by
  have hk := h.first.widen h.one le_rfl (by linarith [h.pos] : s-l'+ε ≤ s-l'+2*ε)
  have := hp.jp
  refine ⟨h.budget,h.toRegime,h.toAmbient,h.tiny,h.weak,
    h.divided (h.band hn hn') hp.wp hp.small,h.divided hk hp.ip hp.idiv,h.aux,
    hp.wp,hp.small.trans (h.order (by linarith [h.sp])),hp.jp,
    dvd_mul_of_dvd_left (dvd_mul_left ..) _,(div_mul_cancel₀ _ (by positivity)).trans h.last,
    h.extent_size,h.span_high,h.extent_prod,?_,?_⟩
  · rcases Switch.polar hp.sign with h'|h' <;> simp [h',ha]
  rcases Switch.polar hp.sign with h'|h' <;> simpa [h'] using hh

theorem retained (hn : K*L ≤ N) (hn' : N ≤ 2*(K*L)) (he : E₀ ⊆ box E)
    (ha : a₁ ≠ 0) (hh : |(a₁:ℝ)| ≤ X^ξ) (hi : Row (span Q M) I)
    (hf : ∀ n ∈ box N, ‖F₀ n‖ ≤ (X^ε)^3) (hg : ∀ k ∈ box K, ‖G₀ k‖ ≤ X^ε)
    (hv : ∀ l ∈ box L, ‖V₀ l‖ ≤ 1) :
    ‖∑ x ∈ Switch.sources N K L (Q*E) (X^(30*ξ)) E₀, Switch.input I a₁ F₀ G₀ V₀ x‖ ≤
      X^(2*s-1300*ξ) :=
  (h.scales hn hn' he).switched h.toAmbient le_rfl h.weak he (fun _ hp => h.deck hn hn' hp ha hh)
    hi hf hg hv

end Field

end
end
end Collisions.Rise
