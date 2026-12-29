module

public import MixedCube.RiLarge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Power margin for each conductor block at the zero frequency -/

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
open PrimeVariance (DC)
open Progressions (Test point point_read readChar onSet onSet_apply sum_high error)
open FreeNumerator.Conduct (twistI chare chare_nn pool mem_pool)
variable {χ ψ : DC d} {Ω : Finset (DC d)}
namespace Field
variable (h : Field X ε ξ s l' M K L Q E)
include h
theorem per_dyad (hn : K*L ≤ N) (hu : N ≤ 2*(K*L))
    (hr : R ∈ cover (X^ξ) (4*(Q*E))) (hf : ∀ n ∈ wide (K*L), ‖α n‖ ≤ (X^ε)^3) :
    ∑ d ∈ wide (Q*E), sieveTerm R α (box N) d ≤ X^(2*s-99*ξ/100) := by
  have hp := h.xp
  have hn' := (h.product.one h.one (by linarith [h.start,h.tinyE])).trans hn
  have hf' (n : ℕ) (hi : n ∈ box N) : ‖α n‖ ≤ (X^ε)^3 := by
    obtain ⟨hl,hh⟩ := (mem_box (h.product.high.nn.trans hn)).mp hi
    exact hf _ ((mem_wide h.product.high.nn).mpr ⟨hn.trans_lt hl,by linarith⟩)
  have hy : Cover X N (s+2*ε) :=
    ⟨h.product.high.nn.trans hn,hu.trans ((h.c2.mul h.product.high hp).weaken
      h.one (by linarith)).le⟩
  have hrp := cover_pos hr
  obtain ⟨hl,hh⟩ := (mem_filter.mp hr).2
  have hr' : Cover X R (s-ξ) := ⟨hrp.le,hh.le.trans
    (((h.fix (c:=4) (by norm_num) (by norm_num)).mul h.full.high hp).weaken
      h.one (by linarith [h.weak,h.sp])).le⟩
  have hc : Cover X (N/R) (s+3*ε-ξ) := by
    have hv := (h.c2.mul hy hp).div hl hp
    rw [show N/R = 2*N/(2*R) by field_simp]
    exact hv.weaken h.one (by linarith)
  have hs := ((h.pow ε).nat 6 hp).mul (h.pair hc hr') hp
  have ht := hy.mul (h.c2.mul (((h.pow ε).nat 3 hp).nat 2 hp) hp) hp
  refine (extended_sieve h.logs h.dp (by linarith [h.low_d,h.dp]) hn' hrp hf').trans ?_
  exact ((h.c2.mul (hs.mul ht hp) hp).weaken h.one
    (by push_cast;rw [max_eq_left (by linarith [h.pos])];linarith [h.slack,h.pos])).le

end Field

end
end
end Collisions.Rise
