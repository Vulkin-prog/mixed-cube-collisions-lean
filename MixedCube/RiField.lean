module

public import MixedCube.SwGoFinish
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Scales of the three-factor estimate above the square root -/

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

def span (Q M : ℝ) := ⌊Q/(20*M)⌋₊
def extent (K L Q E : ℝ) := 4*K*L/(Q*E)

structure Field (X ε ξ s l M K L Q E : ℝ) : Prop extends Ambient X ε, Regime s l 0 where
  budget : Levels.Budget X
  tiny : 10000*ξ ≤ ppm
  slack : 10^6*ε ≤ ξ
  level : 1/2+100000*ξ ≤ s
  mid : Between X M (1-s-ε) (1-s+ξ/1000)
  first : Near X ε (s-l) K
  last : L = X^l
  modSize : Between X Q (1/2-ξ/100) (1/2+1/19200)
  room : Q ≤ X^(s-100000*ξ)
  aux : E = X^(4000*ξ)

namespace Field
variable (h : Field X ε ξ s l' M K L Q E)
include h

theorem sp : 0 < ξ := by linarith [h.slack,h.pos]
theorem little : ξ ≤ 1/10^10 := by have := h.tiny;unfold ppm at this;linarith
theorem ep : 0 < E := by rw [h.aux];exact Real.rpow_pos_of_pos h.xp _
theorem lp : 0 < L := by rw [h.last];exact Real.rpow_pos_of_pos h.xp _
theorem kp : 0 < K := h.first.pos h.xp
theorem mp : 0 < M := h.mid.pos h.xp
theorem qp : 0 < Q := h.modSize.pos h.xp
theorem qx : Q ≤ X := h.top h.modSize.high (by norm_num)
theorem dp : 0 < Q*E := mul_pos h.qp h.ep
theorem product : Near X ε s (K*L) := by
  rw [h.last]
  exact (h.first.mul (Between.id h.xp _) h.xp).widen h.one (by linarith) (by linarith)
theorem full : Between X (Q*E) (1/2) (s-96000*ξ) := by
  rw [h.aux]
  have hh : Between X Q (1/2-ξ/100) (s-100000*ξ) := ⟨h.modSize.low,h.qp.le,h.room⟩
  exact (hh.mul (Between.id h.xp _) h.xp).widen h.one (by linarith [h.sp]) (by linarith)
theorem mx : M ≤ X := h.top h.mid.high (by linarith [h.little,h.start])
theorem tinyE : ε ≤ 1/10^12 := by linarith [h.little,h.slack]
theorem weak : ε ≤ ξ := by linarith [h.slack,h.pos]
theorem five : 5*ε ≤ ξ := by linarith [h.slack,h.pos]
end Field

end
end
end Collisions.Rise
