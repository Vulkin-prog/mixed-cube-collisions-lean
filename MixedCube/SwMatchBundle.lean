module

public import MixedCube.SwMatchLevel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # All the spectral hypotheses from the switched variables -/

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
namespace Matchup
variable {j₁ : Joint e₁ e₂ l₁ l₂}
variable (h : Matchup X ε ξ s l' C K L R H E w t₂ a₁ r j₁)
include h
theorem cross (hi : Row H I) :
    Crossing j₁.u j₁.v (a₁*j₁.a) (-a₁*j₁.b) (X^pulse s) (X^ppm) I I := by
  have ha : Cover X |(a₁:ℝ)| ξ := ⟨abs_nonneg _,h.smallA⟩
  have hh : Row (X^pulse s) I :=
    ⟨hi.pos,fun i hi' => (hi.high i hi').trans h.hSize.le,hi.convex⟩
  have := j₁.ap
  have := j₁.bp
  have hn := h.nz
  refine ⟨j₁.up,j₁.vp,j₁.uv,hh,hh,mul_ne_zero hn (by positivity),
    mul_ne_zero (neg_ne_zero.mpr hn) (by positivity),?_,?_,
    Real.one_le_rpow h.one h.pulse_pos.le⟩
  · rw [Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast]
    exact ((ha.mul h.aSize h.xp).weaken h.one (by linarith [h.tiny,ppm_pos])).le
  · rw [Int.cast_mul,Int.cast_neg,Int.cast_natCast,abs_mul,abs_neg,Nat.abs_cast]
    exact ((ha.mul h.bSize h.xp).weaken h.one (by linarith [h.tiny,ppm_pos])).le

theorem bundle (hz : X^z' = j₁.g * (t₂:ℝ)) (hi : Row H I) :
    Bundle X s l' z' C (j₁.level w) (r*j₁.z) (j₁.width r w)
      j₁.u j₁.v (a₁*j₁.a) (-a₁*j₁.b) I I := by
  refine ⟨Nat.mul_pos h.rp j₁.zp,?_,h.den,?_,fun m hm hc =>
    ⟨h.survey hz hm hc,h.cross hi,h.leftSize hz,h.rightSize hz,j₁.lift_dvd w⟩⟩
  · exact (h.top (h.restrict (dvd_refl _)) (by unfold ppm;linarith [h.stop])).trans
      (le_self_pow₀ h.one (by decide : (20:ℕ) ≠ 0))
  intro c hc
  obtain ⟨_,ha,hb,_⟩ := (arena_iff h.cp).mp hc
  exact j₁.ok ha hb

theorem upper :
    ((mark C K*j₁.width r w:ℕ):ℝ) ≤ X^jHigh s l' := by
  rw [Nat.cast_mul]
  exact ((h.markHigh.mul h.den.2 h.xp).weaken h.one (by unfold jHigh;linarith [ppm_pos])).le

theorem narrow :
    ((mark C K*j₁.width r w:ℕ):ℝ) ≤ C/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine h.toAmbient.high ((show Cover X _ (jHigh s l') from ⟨by positivity,h.upper⟩).mul h.c2 h.xp)
    h.modulus.low ?_
  unfold jHigh ppm
  linarith [h.toRegime.width]

theorem lower :
    X^(l'-4*ppm)*r ≤ ((mark C K*j₁.width r w:ℕ):ℝ) := by
  rw [Nat.cast_mul]
  refine mul_le_mul ((h.order (by linarith [h.tiny,ppm_pos] : l'-4*ppm ≤ l'-202*ξ)).trans
    h.markSize.low) (Nat.cast_le.mpr ?_) (by positivity) (by positivity)
  exact (Nat.le_mul_of_pos_right _ (boxed h.ep.le h.leftE).1).trans (j₁.width_ge h.wp r)

end Matchup

end
end
end Collisions.Switch
