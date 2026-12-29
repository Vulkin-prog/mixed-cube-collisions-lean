module

public import MixedCube.RiLargePrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The zero frequency, including all factorizations of the augmented modulus -/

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
theorem per_cover (hr : R ∈ cover (X^ξ) (4*(Q*E)))
    (hf : ∀ n ∈ wide (K*L), ‖α n‖ ≤ (X^ε)^3) :
    ∑ d ∈ wide (Q*E), sieveTerm R α (wide (K*L)) d ≤ X^(2*s-98*ξ/100) := by
  let T (N : ℝ) (d : ℕ) := sieveTerm R α (box N) d
  have hh (d : ℕ) (_ : d ∈ wide (Q*E)) :
      sieveTerm R α (wide (K*L)) d ≤ 2*(T (K*L) d + T (2*(K*L)) d) := by
    refine le_trans (mul_le_mul_of_nonneg_left (chare_split ..) (by positivity)) ?_
    unfold T sieveTerm
    exact le_of_eq (by ring)
  refine (sum_le_sum hh).trans ?_
  rw [← mul_sum,sum_add_distrib]
  have hu : K*L ≤ 2*(K*L) := by linarith [h.product.high.nn]
  have hv := h.pow (2*s-99*ξ/100)
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (h.per_dyad le_rfl hu hr hf) (h.per_dyad hu le_rfl hr hf))
      (by norm_num : (0:ℝ) ≤ 2)).trans
    ((h.c2.mul (h.pair hv hv) h.xp).weaken h.one
      (by rw [max_self];linarith [h.slack,h.pos])).le

theorem zero (he : E₀ ⊆ box E) (hf : ∀ n ∈ wide (K*L), ‖α n‖ ≤ (X^ε)^3) :
    ∑ e ∈ E₀, ∑ q ∈ lanes (Q*E) e, energy (K*L) (X^ξ) α (q*e) ≤ X^(2*s-97*ξ/100) := by
  have hp := h.xp
  let J := cover (X^ξ) (4*(Q*E))
  have hj : Cover X (J.card:ℝ) ε :=
    ⟨by positivity,h.logs.cover_size _ (by linarith [h.prim]) (by linarith [h.low_d])⟩
  have hu (d : ℕ) (hd : d ∈ wide (Q*E)) :
      tau d * energy (K*L) (X^ξ) α d ≤ X^ε * ∑ R ∈ J, sieveTerm R α (wide (K*L)) d := by
    obtain ⟨hl,hh⟩ := (mem_wide h.dp.le).mp hd
    have hd' : 0 < d := by exact_mod_cast h.dp.trans hl
    have ht := h.tau_bound ((hh.trans h.low_d).trans
      (le_self_pow₀ h.one (by decide : (20:ℕ) ≠ 0)))
    refine mul_le_mul ht ?_ (energy_nn ..) (by positivity)
    simpa only [sieveTerm,J,mul_sum] using energy_cover hd' hh (K*L) (X^ξ) α
  have he' (e : ℕ) (he₀ : e ∈ E₀) := (Switch.boxed h.ep.le (he he₀)).1
  refine (lane_fold h.dp.le he' _ (fun d _ => energy_nn _ _ α d)).trans ((sum_le_sum hu).trans ?_)
  rw [← mul_sum,sum_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum
    (fun _ hr => h.per_cover hr hf)) (by positivity : 0 ≤ X^ε)) ?_
  rw [sum_const,nsmul_eq_mul]
  exact (((h.pow ε).mul (hj.mul (h.pow _) hp) hp).weaken h.one
    (by linarith [h.slack,h.pos])).le

end Field

end
end
end Collisions.Rise
