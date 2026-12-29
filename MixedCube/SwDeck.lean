module

public import MixedCube.SwMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Scales for the switched Cauchy inequality -/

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

def mark (C K : ℝ) := ⌊C/(100*K)⌋₊
def wheel (R E : ℝ) (w : ℕ) := Nat.factorial ⌊R⌋₊ * Nat.factorial ⌊2*E⌋₊ * w

structure Deck (X ε ξ s l C K L R H E : ℝ) (w t₂ : ℕ) (a : ℤ) : Prop
    extends Levels.Budget X, Regime s l 0 where
  fine : Ambient X ε
  tiny : 10000*ξ ≤ ppm
  gap : ε ≤ ξ
  modSize : Between X C (s-100*ξ) (s+100*ξ)
  kSize : Between X K (s-l-100*ξ) (s-l+100*ξ)
  lift : E = X^(4000*ξ)
  wp : 0 < w
  smallW : (w:ℝ) ≤ X^(60*ξ)
  tp : 0 < t₂
  td : t₂ ∣ w
  side : L * t₂ = X^l
  rSize : Cover X R (s-1/2)
  hSize : Cover X H (pulse s)
  saving : Cover X (R*H) (l-3900*ξ)
  nz : a ≠ 0
  smallA : |(a:ℝ)| ≤ X^ξ

namespace Deck
variable (h : Deck X ε ξ s l' C K L R H E w t₂ a₁)
include h

theorem slack : 0 < ξ := h.fine.pos.trans_le h.gap
theorem ep : 0 < E := by rw [h.lift]; exact Real.rpow_pos_of_pos h.xp _
theorem cp : 0 < C := h.modSize.pos h.xp
theorem kp : 0 < K := h.kSize.pos h.xp

theorem wp' : Cover X (w:ℝ) (60*ξ) := ⟨by positivity,h.smallW⟩
theorem tp' : (t₂:ℝ) ≤ w := Nat.cast_le.mpr <| Nat.le_of_dvd h.wp h.td
theorem tSize : Cover X (t₂:ℝ) (60*ξ) := ⟨by positivity,h.tp'.trans h.smallW⟩

theorem lSize : Between X L (l'-60*ξ) l' := by
  have hp := h.xp
  have ht := h.tp
  have hl := h.side
  have hl' : 0 < L := pos_of_mul_pos_left (hl.symm ▸ Real.rpow_pos_of_pos hp l') (by positivity)
  have he : (1:ℝ) ≤ t₂ := by exact_mod_cast ht
  refine ⟨?_,hl'.le,by rw [← hl];nlinarith⟩
  rw [Real.rpow_sub hp,div_le_iff₀ (by positivity),← hl]
  exact mul_le_mul_of_nonneg_left h.tSize.le hl'.le

theorem lp : 0 < L := h.lSize.pos h.xp
theorem smallw : (w:ℝ) ≤ X^ppm := (h.wp'.weaken h.one (by linarith [h.tiny,ppm_pos])).le
theorem modulus : Between X C (s-4*ppm) (s+4*ppm) :=
  h.modSize.widen h.one (by linarith [h.tiny,ppm_pos]) (by linarith [h.tiny,ppm_pos])
end Deck

end
end
end Collisions.Switch
