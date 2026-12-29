module

public import MixedCube.RiFactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Completion of an individual conductor term in the mixed product -/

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

def mixedTerm (n m e f : ℕ) (j : ℤ) (q : ℕ) :=
  if n.Coprime (q*e) ∧ m.Coprime (q*e) ∧ f ∣ q*e
    then ((q*e).totient:ℂ)⁻¹ * spin q n j else 0

def periodStep (e f d : ℕ) := (stride f e).lcm (stride d e)

theorem mixed_eq (hd : 0 < D) (hq : q ∈ lanes D e) (hf : 0 < f) (hn : n.Coprime e)
    (hm : m.Coprime e) (j : ℤ) :
    mixedTerm n m e f j q = ∑ d ∈ upto (4*D), localFactor d *
      (((((q:ℝ)*e)⁻¹:ℝ):ℂ) * progressionTerm n m (periodStep e f d) j q) := by
  rw [mixedTerm,totient_split hd hq,mul_sum,sum_mul,show ∀ (P : Prop) [Decidable P] (S : Finset ℕ) (F : ℕ → ℂ),
    (if P then ∑ d ∈ S, F d else 0) = ∑ d ∈ S, if P then F d else 0 from
      fun P _ S F => by by_cases h : P <;> simp [h]]
  refine sum_congr rfl fun d hi => ?_
  have hp := ((FreeNumerator.mem_upto (by positivity)).mp hi).1
  simp only [progressionTerm,periodStep,reciprocal,Nat.lcm_dvd_iff,← stride_dvd hf,
    ← stride_dvd hp,Nat.coprime_mul_iff_right]
  simp only [Nat.coprime_comm (m:=q)]
  split_ifs <;> first | tauto | ring

theorem mixed_sum (hx : Ambient X ε) (hd : 0 < D) (hu : 4*D ≤ 2*X)
    (hs : ((lanes D e).card:ℝ) ≤ Q) (hn : 0 < n) (hm : 0 < m) (hf : 0 < f) (j : ℤ) :
    ‖∑ q ∈ lanes D e, mixedTerm n m e f j q‖ ≤
      ((X^ε)^2 * X^ε) * (2*D⁻¹ * (tau m * baseCost n j Q)) := by
  have hp := hx.xp
  have h₀ := base_nn hn ((Nat.cast_nonneg _).trans hs) j
  have ht : 0 ≤ tau m := by unfold tau;positivity
  by_cases he : n.Coprime e ∧ m.Coprime e
  · rw [sum_congr rfl (fun q hq => mixed_eq hd hq hf he.1 he.2 j),sum_comm]
    simp only [← mul_sum]
    refine (norm_sum_le ..).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (local_total hx hd.le hu) (by positivity)))
    rw [sum_mul]
    refine sum_le_sum fun d hi => ?_
    have hdp := ((FreeNumerator.mem_upto (by positivity)).mp hi).1
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (inverse_sum hd hs hn hm
      (Nat.lcm_pos (stride_pos hf _) (stride_pos hdp _)) j) (norm_nonneg _)
  have hz (q : ℕ) : mixedTerm n m e f j q = 0 := by
    unfold mixedTerm
    simp only [Nat.coprime_mul_iff_right]
    split <;> tauto
  simp only [hz,sum_const_zero,norm_zero]
  positivity

end
end
end Collisions.Rise
