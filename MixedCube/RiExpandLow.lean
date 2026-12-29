module

public import MixedCube.RiTotalAA
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Products with the conductor projection, expanded at the original indices -/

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

def entry (D W : ℝ) (I : Finset ℕ) (a : ℤ) (R : ℕ → ℕ → ℕ → ℂ) (n m e : ℕ) :=
  ∑ q ∈ lanes D e, ∑ b ∈ units (q*e),
     R (q*e) b n * low W (q*e) b m * oscillation I a b q

theorem raw_entry (hd : 0 ≤ D) (W : ℝ) (I : Finset ℕ) (a : ℤ) (n m e : ℕ) :
    entry D W I a rawTest n m e =
      ∑ q ∈ lanes D e, low W (q*e) n m * oscillation I a n q := by
  refine sum_congr rfl fun q hq => ?_
  let g (b : ℕ) := low W (q*e) b m * oscillation I a b q
  have hh (b : ℕ) (hb : (n:ZMod (q*e)) = b) : g b = g n := by
    unfold g
    rw [osc_dep (lane_pos hd hq) e hb]
    exact congrArg (· * oscillation I a n q) (low_dep W m hb)
  simp only [mul_assoc]
  refine Eq.trans (raw_sum (lane_up hd hq) n g hh) ?_
  by_cases hn : n.Coprime (q*e)
  · exact ite_eq_left hn
  simp [low,hn]

theorem inner_low (hd : 0 ≤ D) (P W : ℝ) (α : ℕ → ℂ) (E₀ I : Finset ℕ) (a : ℤ)
    (R : ℕ → ℕ → ℕ → ℂ) :
    inner D E₀ I a (column P α R) (column P α (low W)) =
      ∑ n ∈ wide P, ∑ m ∈ wide P, ∑ e ∈ E₀,
        α n * conj (α m) * entry D W I a R n m e := by
  let f (e q b n m : ℕ) := α n * conj (α m) *
    (R (q*e) b n * low W (q*e) b m * oscillation I a b q)
  have he : inner D E₀ I a (column P α R) (column P α (low W)) =
      ∑ e ∈ E₀, ∑ q ∈ lanes D e, ∑ b ∈ units (q*e), ∑ n ∈ wide P, ∑ m ∈ wide P,
        f e q b n m := by
    refine sum_congr rfl fun e _ => sum_congr rfl fun q hq => sum_congr rfl fun b _ => ?_
    rw [column_conj (lane_up hd hq),column,sum_mul,sum_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_sum,sum_mul]
    exact sum_congr rfl fun m _ => by unfold f;ring
  rw [he,shift_lane]
  refine sum_congr rfl fun n _ => ?_
  rw [shift_lane]
  simp only [entry,mul_sum,f]

end
end
end Collisions.Rise
