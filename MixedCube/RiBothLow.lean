module

public import MixedCube.RiExpandLow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Summing the off-zero terms involving the low part -/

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

theorem sum_cover (hp : 0 < X) (hc : Cover X (S.card:ℝ) s)
    (hu : ∀ i ∈ S, Cover X ‖a₀ i‖ t) : Cover X ‖∑ i ∈ S, a₀ i‖ (s+t) := by
  refine ⟨norm_nonneg _,(norm_sum_le ..).trans ?_⟩
  rw [Real.rpow_add hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc.le (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i hi => (hu i hi).le

namespace Field
variable (h : Field X ε ξ s l' M K L Q E)
include h

theorem wide_size : Cover X ((wide (K*L)).card:ℝ) (s+2*ε) :=
  ⟨by positivity,(wide_card h.product.high.nn).trans
    (((h.fix (c:=4) (by norm_num) (by norm_num)).mul h.product.high h.xp).weaken
      h.one (by linarith)).le⟩

theorem height_e (he : E₀ ⊆ box E) : Cover X (E₀.card:ℝ) (ε+4000*ξ) :=
  ⟨by positivity,(h.lifts he).trans (h.c2.mul h.eScale h.xp).le⟩

theorem merged (he : E₀ ⊆ box E) (hi : Row (span Q M) I)
    (ha : a₁ ≠ 0) (hh : |(a₁:ℝ)| ≤ X^ξ)
    (hg : ∀ k ∈ box K, ‖G₀ k‖ ≤ X^ε) (hv : ∀ l ∈ box L, ‖V₀ l‖ ≤ 1)
    (hr : π₁ = rawTest ∨ π₁ = low (X^ξ)) :
    ‖inner (Q*E) E₀ I a₁ (column (K*L) (join K L G₀ V₀) π₁)
      (column (K*L) (join K L G₀ V₀) (low (X^ξ)))‖ ≤ X^(2*s-1/50) := by
  have hp := h.xp
  have hu (n : ℕ) (hn : n ∈ wide (K*L)) :
      Cover X ‖join K L G₀ V₀ n‖ (3*ε) :=
    ⟨norm_nonneg _,(h.normal hg hv n (wide_sub h.product.high.nn hn)).trans
      (((h.pow ε).nat 3 hp).weaken h.one (by push_cast;linarith)).le⟩
  have hc := h.wide_size
  rw [inner_low h.dp.le]
  refine (show Cover X _ ((s+2*ε)+((s+2*ε)+((ε+4000*ξ)+(3*ε+3*ε+ -(27/1000))))) from ?_).le.trans
    (h.order (by linarith [h.tinyE,h.little]))
  apply sum_cover hp hc
  intro n hn
  apply sum_cover hp hc
  intro m hm
  apply sum_cover hp (h.height_e he)
  intro e he'
  rw [norm_mul,norm_mul,Complex.norm_conj]
  refine ((hu n hn).mul (hu m hm) hp).mul ⟨norm_nonneg _,?_⟩ hp
  rcases hr with rfl|rfl
  · rw [raw_entry h.dp.le]
    obtain ⟨hl,hu'⟩ := (mem_wide h.product.high.nn).mp hn
    obtain ⟨hl',hv'⟩ := (mem_wide h.product.high.nn).mp hm
    have hm' : 0 < m := by exact_mod_cast h.product.high.nn.trans_lt hl'
    exact h.crossed hl hu' hm' hv' (he he') ha hh hi
  exact (h.projected_pair n m (he he') ha hh hi).trans (h.order (by norm_num))

end Field

end
end
end Collisions.Rise
