module

public import MixedCube.SwMark
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The common period and individual denominators -/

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

structure Matchup (X ε ξ s l C K L R H E : ℝ) (w t₂ : ℕ) (a : ℤ)
    (r : ℕ) (j₁ : Joint e₁ e₂ l₁ l₂) : Prop
    extends Deck X ε ξ s l C K L R H E w t₂ a where
  leftE : e₁ ∈ box E
  rightE : e₂ ∈ box E
  leftL : l₁ ∈ box L
  rightL : l₂ ∈ box L
  switch : r ∈ upto R

theorem wheel_pos (R E : ℝ) (hw : 0 < w) : 0 < wheel R E w :=
  Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hw

namespace Matchup
variable {j₁ : Joint e₁ e₂ l₁ l₂}
variable (h : Matchup X ε ξ s l' C K L R H E w t₂ a₁ r j₁)
include h


theorem rp : 0 < r := ((FreeNumerator.mem_upto h.rSize.nn).mp h.switch).1

theorem rHigh : Cover X (r:ℝ) (s-1/2) :=
  ⟨by positivity,((FreeNumerator.mem_upto h.rSize.nn).mp h.switch).2.trans h.rSize.le⟩

theorem wd : j₁.width r w ∣ wheel R E w := by
  have he {e : ℕ} (ht : e ∈ box E) : r*e*w ∣ wheel R E w := by
    obtain ⟨hp,hu⟩ := boxed h.ep.le ht
    have hh := Nat.le_floor ((FreeNumerator.mem_upto h.rSize.nn |>.mp h.switch).2)
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.dvd_factorial h.rp hh) (Nat.dvd_factorial hp (Nat.le_floor hu))) (dvd_refl w)
  rw [j₁.denom]
  exact Nat.lcm_dvd (he h.leftE) (he h.rightE)

theorem aSize : Cover X (j₁.a:ℝ) (5000*ξ) := by
  have ha : j₁.a ≤ e₁ := (Nat.le_mul_of_pos_left j₁.a j₁.zp).trans_eq j₁.eLeft.symm
  exact ⟨by positivity,(Nat.cast_le.mpr ha).trans ((boxed h.ep.le h.leftE).2.trans h.liftHigh.le)⟩
theorem bSize : Cover X (j₁.b:ℝ) (5000*ξ) := by
  have ha : j₁.b ≤ e₂ := (Nat.le_mul_of_pos_left j₁.b j₁.zp).trans_eq j₁.eRight.symm
  exact ⟨by positivity,(Nat.cast_le.mpr ha).trans ((boxed h.ep.le h.rightE).2.trans h.liftHigh.le)⟩
theorem zSize : Cover X (j₁.z:ℝ) (5000*ξ) := by
  have ha : j₁.z ≤ e₁ := (Nat.le_mul_of_pos_right j₁.z j₁.ap).trans_eq j₁.eLeft.symm
  exact ⟨by positivity,(Nat.cast_le.mpr ha).trans ((boxed h.ep.le h.leftE).2.trans h.liftHigh.le)⟩

theorem den : DenRange X s (j₁.width r w) := by
  refine ⟨j₁.width_pos h.rp h.wp,?_⟩
  simp only [Joint.width,Joint.join,Nat.cast_mul]
  have hp := h.xp
  exact ((((h.rHigh.mul h.zSize hp).mul h.aSize hp).mul h.bSize hp).mul h.wp' hp).weaken
    h.one (by linarith [h.tiny,ppm_pos])
end Matchup

end
end
end Collisions.Switch
