module

public import MixedCube.RiShade
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Cauchy over the short factor and the lifted classes -/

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
theorem match_length (hq : q ∈ box Q) (m : ℕ) (hm : m ∈ box M) :
    6*span Q M*m ≤ q := by
  have ht := mul_le_mul_of_nonneg_left ((mem_box h.mp.le).mp hm).2
    (by positivity : 0 ≤ 6*(span Q M:ℝ))
  have hs := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (span Q M)) h.mp.le
  have hl := ((mem_box h.qp.le).mp hq).1
  have h' : 6*(span Q M:ℝ)*m ≤ q := by linarith [h.span_upper]
  exact_mod_cast h'

theorem lane_mem (hq : q ∈ box Q) (he : e ∈ box E) : q ∈ lanes (Q*E) e := by
  obtain ⟨hl,hu⟩ := (mem_box h.qp.le).mp hq
  obtain ⟨hl',hu'⟩ := (mem_box h.ep.le).mp he
  exact (mem_lanes h.dp.le).mpr ⟨mul_lt_mul' hl.le hl' h.ep.le (h.qp.trans hl),
    (mul_le_mul hu hu' (by positivity) (h.qp.le.trans hl.le |>.trans hu)).trans_eq (by ring)⟩

theorem sift_sq (hq : q ∈ box Q) (he : e ∈ box E) (hc : IsCoprime (q:ℤ) a₁)
    (hb : ∀ m ∈ box M, ‖β m‖ ≤ X^ε) (α : ℕ → ℂ) :
    let R := remainder (K*L) (X^ξ) α
    ‖sift M (K*L) (X^ξ) α β a₁ q e‖^2 ≤
      16*M*E*(X^ε)^2 * ∑ b ∈ units (q*e), ‖R (q*e) b‖^2 * shade (span Q M) a₁ q b := by
  let R := remainder (K*L) (X^ξ) α
  have hp := in_box hq
  have : NeZero q := ⟨hp.ne'⟩
  have hm := h.mp
  have hy := h.ep
  have hv := h.xp
  dsimp only
  rw [sift_eq hp (in_box he) hc]
  refine (cauchy _).trans ?_
  have hu := sum_le_sum (s:=box M) (fun m hi =>
    fibre_sq hp (target_unit hc) (hb m hi) e (R (q*e)))
  rw [← mul_sum] at hu
  have ht := hu.trans (mul_le_mul_of_nonneg_left
    (shade_dom hp h.span_pos (h.match_length hq) a₁ e (R (q*e))) (by positivity))
  refine (mul_le_mul (FreeNumerator.card_box hm.le) ht (by positivity) (by positivity)).trans ?_
  have hs := sum_nonneg (s:=units (q*e)) fun b _ =>
    mul_nonneg (sq_nonneg ‖R (q*e) b‖) (shade_nn (span Q M) a₁ q b)
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((mem_box hy.le).mp he).2 (sq_nonneg _))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hs)) (by positivity : 0 ≤ 2*M)) ?_
  unfold R
  exact le_of_eq (by ring)

end Field

end
end
end Collisions.Rise
