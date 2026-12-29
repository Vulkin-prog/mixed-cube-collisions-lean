module

public import MixedCube.RiZero
public import MixedCube.SwTriangle
public import MixedCube.SwFold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Fejér kernel centered at the reciprocal residue -/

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

def spot (q : ℕ) (a : ℤ) (b : ℕ) := ((a:ZMod q)*(b:ZMod q)⁻¹).val

def shade (H : ℕ) (a : ℤ) (q b : ℕ) := lamp q H (spot q a b)

theorem shade_nn (H : ℕ) (a : ℤ) (q b : ℕ) : 0 ≤ shade H a q b := lamp_nn ..

theorem shade_eq (hq : 0 < q) (H : ℕ) (a : ℤ) (b : ℕ) :
    (shade H a q b:ℂ) = triangle H (fun j => spin b q (a*j)) / (H:ℂ)^2 := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [shade,lamp,peak,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,Pairs.wave_complex]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have he := ch_int hq (((i:ℤ)-j)*spot q a b)
  rw [Int.cast_mul,Int.cast_natCast,spot,ZMod.natCast_zmod_val] at he
  dsimp only
  rw [spin_ch hq,Int.cast_mul,mul_comm (a:ZMod q),mul_assoc,he]
  change phase _ = FreeNumerator.e _ _
  rw [FreeNumerator.e,spot]
  congr 1
  push_cast
  ring

theorem near_shade (hq : 0 < q) (hn : 0 < n) (hb : b.Coprime q)
    (hm : 6*n*m ≤ q) (hc : (m:ZMod q)*b = a₁) : 1/4 ≤ shade n a₁ q b := by
  have : NeZero q := ⟨hq.ne'⟩
  have hlt : m < q := by nlinarith
  have ht : spot q a₁ b = m := by
    rw [spot,← hc,mul_assoc,ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime b _).mpr hb),mul_one,
      ZMod.val_natCast_of_lt hlt]
  rw [shade,ht]
  exact lamp_near hn hq hm

end
end
end Collisions.Rise
