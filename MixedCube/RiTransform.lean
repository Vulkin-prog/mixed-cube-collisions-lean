module

public import MixedCube.RiCrossed
public import MixedCube.PeriodInversion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Complete reciprocal sums with additive twists -/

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

def units (d : ℕ) := (range d).filter fun b => b.Coprime d

theorem mem_units : b ∈ units d ↔ b < d ∧ b.Coprime d := by simp [units]

def FourierBound (d : ℕ) (F : ℕ → ℂ) (T : ℝ) :=
  ∀ r : ℤ, ‖∑ b ∈ units d, FreeNumerator.e d (r*b) * F b‖ ≤ T

theorem spin_up (hq : 0 < q) (he : 0 < e) (hc : b.Coprime (q*e)) (j : ℤ) :
    spin b q j = spin b (q*e) (j*e) := by
  have hh := (Nat.coprime_mul_iff_right.mp hc).1
  have hi : (invN (q*e) b:ZMod q) = invN q b := by
    apply ((ZMod.isUnit_iff_coprime b q).mpr hh).mul_left_cancel
    rw [Switch.invN_down (Nat.mul_pos hq he) hc (dvd_mul_right q e),invN_mul hq hh]
  rw [spin,spin,mul_comm q e,mul_comm j (e:ℤ), mul_assoc,FreeNumerator.e_reduce he,mul_comm e q]
  apply e_eq_of_mod hq
  rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,hi]

open RML.ExpSum.Weil in
theorem spin_fourier (hq : 0 < q) (he : 0 < e) (j : ℤ) :
    FourierBound (q*e) (fun b => spin b q j) (coeff (q*e) (j*e)) := by
  have hd := Nat.mul_pos hq he
  have : NeZero (q*e) := ⟨hd.ne'⟩
  intro r
  dsimp only
  have ht := FreeNumerator.Kl.k_bound (q:=q*e) (j*e) isUnit_one (r:ZMod (q*e))
  rw [mul_one,← sum_reciprocalPhase_eq_kloostermanUnitSum,← Marked.sum_residues] at ht
  refine le_trans (le_of_eq ?_) ht
  congr 1
  rw [units,sum_filter]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : b.Coprime (q*e)
  · rw [ite_eq_left hb,spin_up hq he hb,spin,e_std hd,e_std hd,reciprocalPhase,
      ite_eq_left ((ZMod.isUnit_iff_coprime b _).mpr hb),Int.cast_mul,Int.cast_natCast,
      Int.cast_mul,Int.cast_natCast,invN_coe hd]
  rw [ite_eq_right hb,reciprocalPhase,ite_eq_right (mt (ZMod.isUnit_iff_coprime b _).mp hb),mul_zero]

end
end
end Collisions.Rise
