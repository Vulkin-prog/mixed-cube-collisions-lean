module

public import MixedCube.RiDamp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Modulus, totient and Kloosterman coefficients in the projected product -/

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
namespace Field
variable (h : Field X ε ξ s l' M K L Q E)
include h
theorem eScale : Cover X E (4000*ξ) := by rw [h.aux];exact h.pow _
theorem eu (he : e ∈ box E) : Cover X (e:ℝ) (ε+4000*ξ) :=
  ⟨by positivity,((mem_box h.ep.le).mp he).2.trans (h.c2.mul h.eScale h.xp).le⟩

theorem du (hq : q ∈ lanes (Q*E) e) :
    Q*E < ((q*e:ℕ):ℝ) ∧ ((q*e:ℕ):ℝ) ≤ 4*(Q*E) := by
  rw [Nat.cast_mul]
  exact (mem_lanes h.dp.le).mp hq

theorem inv_phi (hl : Q*E < (d:ℝ)) (hu : (d:ℝ) ≤ 4*(Q*E)) :
    Cover X (d.totient:ℝ)⁻¹ (2*ε-1/2) := by
  have hp := h.xp
  have h₀ := h.dp.trans hl
  have ht := h.logs.phi (by exact_mod_cast h₀ : 0 < d) (by linarith [h.low_d])
  have hg := ((h.pow ε).nat 2 hp).div (h.full.low.trans hl.le) hp
  refine ⟨by positivity,le_trans ?_ (hg.weaken h.one (by push_cast;linarith)).le⟩
  rw [le_div_iff₀ h₀,mul_comm,← div_eq_mul_inv]
  exact ht

theorem minor_coeff (hq : q ∈ lanes (Q*E) e) (he : e ∈ box E) (ha : a₁ ≠ 0)
    (hh : |(a₁:ℝ)| ≤ X^ξ) (hi : 0 < i) (hu : (i:ℝ) ≤ span Q M) :
    Cover X (coeff (q*e) (a₁*i*e)) (36/100) := by
  have hp := h.xp
  have hd := (h.du hq).2
  have hc : Cover X ((q*e:ℕ):ℝ) (601/1000) :=
    ⟨by positivity,hd.trans (((h.fix (c:=4) (by norm_num) (by norm_num)).mul h.full.high hp).weaken
      h.one (by linarith [h.stop,h.tinyE,h.sp])).le⟩
  have ht : Cover X (tau (q*e)) ε := ⟨by unfold tau;positivity,h.tau_bound
    ((hd.trans h.low_d).trans (le_self_pow₀ h.one (by decide : (20:ℕ) ≠ 0)))⟩
  have hs := (Switch.boxed h.ep.le he).1
  have hj : a₁*(i:ℤ)*e ≠ 0 := mul_ne_zero (mul_ne_zero ha (by positivity)) (by positivity)
  have hn : Cover X (ng (q*e) (a₁*i*e):ℝ) (103/1000) := by
    refine ⟨by positivity,(Nat.cast_le.mpr <| Nat.gcd_le_right (q*e) (Int.natAbs_pos.mpr hj)).trans ?_⟩
    rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul]
    have hi' := h.fixed_h hh hu
    rw [Int.natAbs_neg] at hi'
    exact ((hi'.mul (h.eu he) hp).weaken h.one (by linarith [h.little,h.tinyE])).le
  exact ((ht.mul (h.budget.root hc) hp).mul (h.budget.root hn) hp).weaken h.one (by linarith [h.tinyE])

end Field

end
end
end Collisions.Rise
