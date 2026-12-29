module

public import MixedCube.RiPrimes
public import MixedCube.Quad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The deleted-prime error, charged to divisors of the exact shift -/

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
open Switch (lamp lamp_nn lamp_near triangle triangle_norm init_row)
open Progressions (delta_high delta_zero)
open FreeNumerator.Conduct (zeta lifted)
open DirichletCharacter (changeLevel conductor_changeLevel)
open Complements.Central (target target_coe target_unit in_box)
variable {Q₀' : Finset ℕ}
namespace Field
variable (h : Field X ε ξ s l' M K L Q E)
include h
theorem at_wide (hn : n ∈ wide (K*L)) (hh : |(a₁:ℝ)| ≤ X^ξ) : Marked.At a₁ n M (X^ε) := by
  obtain ⟨hl,hu⟩ := (mem_wide h.product.high.nn).mp hn
  have hp := h.xp
  have hm := h.mp
  have hd (m : ℕ) (hm : m ∈ box M) : 0 < (m:ℝ)*n-a₁ := by
    have hu' : (1:ℝ) ≤ m := by exact_mod_cast in_box hm
    have ht := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) n) hu'
    linarith [le_abs_self (a₁:ℝ),h.small_a,h.qN,h.qp]
  refine ⟨fun m hm => (show (0:ℤ) < (m:ℤ)*n-a₁ by exact_mod_cast hd m hm).ne',?_⟩
  intro m hi
  apply h.tau_bound
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_sub,Int.cast_mul,
    Int.cast_natCast,Int.cast_natCast,abs_of_pos (hd m hi)]
  have hs : (m:ℝ)*n ≤ (2*X)*X := mul_le_mul
    (((mem_box hm.le).mp hi).2.trans (by linarith [h.mx])) (hu.trans h.productX)
    (by positivity) (by positivity)
  have ht := pow_le_pow_right₀ h.one (by decide : (3:ℕ) ≤ 20)
  refine le_trans ?_ ht
  have ha := neg_le_abs (a₁:ℝ)
  have hh' : X^ξ ≤ X := h.top (h.pow _) (by linarith [h.little])
  nlinarith [mul_le_mul_of_nonneg_right h.large (sq_nonneg X),h.large]

theorem wide_delta (hj : J ⊆ box Q) (hc : ∀ q ∈ J, IsCoprime (q:ℤ) a₁) (hn : n ∈ wide (K*L))
    (hh : |(a₁:ℝ)| ≤ X^ξ) :
    ∑ q ∈ J, ∑ m ∈ box M, ‖chiDelta (X^ξ) q (target a₁ q) (m*n)‖ ≤ 6*(X^ε)^3*M := by
  have hx := h.xp
  have hw : X^ξ ≤ M := h.toAmbient.low h.mid.low (by linarith [h.stop,h.little,h.tinyE])
  have hd : Marked.Dyad a₁ J Q M (X^ξ) (X^ε) := ⟨h.qp,by positivity,hw,h.logs.one,hj,hc,
    fun _ hq => h.tau_box h.qp.le h.qx _ (hj hq),h.tau_box h.mp.le h.mx⟩
  refine (sum_le_sum (fun q _ => sum_le_sum (fun m _ =>
    Marked.norm_delta a₁ (X^ξ) n m q))).trans ?_
  simp only [sum_add_distrib]
  refine (add_le_add (hd.hit_all (h.at_wide hn hh)) (hd.low_all n)).trans ?_
  have h₀ := le_self_pow₀ h.logs.one (by decide : (3:ℕ) ≠ 0)
  linarith [mul_le_mul_of_nonneg_right h₀ h.mp.le]

end Field

end
end
end Collisions.Rise
