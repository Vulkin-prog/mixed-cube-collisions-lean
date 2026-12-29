module

public import MixedCube.SwMatchSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Compensation for the short factor removed before switching -/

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
theorem leftSize (hz : X^z' = j₁.g * (t₂:ℝ)) : Between X j₁.u (l'-z') (l'-z'+ppm) :=
  h.side_band hz h.leftL j₁.lLeft

theorem rightSize (hz : X^z' = j₁.g * (t₂:ℝ)) : Between X j₁.v (l'-z') (l'-z'+ppm) :=
  h.side_band hz h.rightL j₁.lRight

theorem lev (hz : X^z' = j₁.g * (t₂:ℝ)) :
    Between X (j₁.level w) (2*l'-z') (2*l'-z'+8*ppm) := by
  have hp := h.xp
  have hg : X^z' ≤ (w:ℝ)^2*j₁.g := by
    rw [hz,mul_comm]
    have hw : (1:ℝ) ≤ w := by exact_mod_cast h.wp
    exact mul_le_mul_of_nonneg_right (h.tp'.trans (by nlinarith)) (by positivity)
  have he : Between X ((w:ℝ)^2*j₁.g) z' (60*ξ*2+z') := by
    refine ⟨hg,?_⟩
    simpa using ((h.wp'.nat 2 hp).mul (h.gband hz).high hp)
  have hh := (he.mul (h.leftSize hz) hp).mul (h.rightSize hz) hp
  have ha := h.factor (by exact_mod_cast j₁.ap : (1:ℝ) ≤ j₁.a) h.aSize.le
  have hb := h.factor (by exact_mod_cast j₁.bp : (1:ℝ) ≤ j₁.b) h.bSize.le
  simp only [Joint.level,Nat.cast_mul,Nat.cast_pow]
  exact ((hh.mul ha hp).mul hb hp).widen h.one (by linarith) (by linarith [h.tiny,ppm_pos])

theorem restrict {m : ℕ} (hm : m ∣ r*j₁.z) :
    Cover X (m:ℝ) (s-1/2+ppm) := by
  have h₀ := Nat.cast_le (α:=ℝ) |>.mpr (Nat.le_of_dvd (Nat.mul_pos h.rp j₁.zp) hm)
  rw [Nat.cast_mul] at h₀
  exact ⟨by positivity,h₀.trans ((h.rHigh.mul h.zSize h.xp).weaken
    h.one (by linarith [h.tiny,ppm_pos])).le⟩

theorem survey (hz : X^z' = j₁.g * (t₂:ℝ)) (hm : m ∈ (r*j₁.z).divisors)
    (hc : (j₁.level w).Coprime m) :
    Survey X s l' z' C (j₁.level w) m := by
  refine ⟨h.toBudget,h.regime hz,h.modulus,h.lev hz,Nat.pos_of_mem_divisors hm,hc,?_⟩
  rw [Nat.cast_mul]
  refine h.top ((h.lev hz).high.mul (h.restrict (Nat.mem_divisors.mp hm).1) h.xp) ?_
  unfold ppm
  linarith [h.toRegime.width,h.stop,(h.regime hz).gcd]

end Matchup

end
end
end Collisions.Switch
