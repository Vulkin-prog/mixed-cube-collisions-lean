module

public import MixedCube.RiMainPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The nearest signed remainder of the inverse phase -/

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

def oscillation (I : Finset ℕ) (a : ℤ) (n q : ℕ) := ∑ i ∈ I, spin n q (a*i)

def digit (a : ℤ) (n q : ℕ) := Levels.gap q 1 a 0 (invN q n)
def edge (a : ℤ) (n r : ℕ) := (((n:ℤ)*r)^2-a^2).natAbs

theorem digit_size (hq : 0 < q) (a : ℤ) (n : ℕ) :
    ((digit a n q).natAbs:ℝ) = (q:ℝ) * circ (Levels.turn q 1 a 0 (invN q n)) := by
  have hh := Levels.gap_size hq (by decide : 0 < 1) a 0 (invN q n)
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast,Nat.cast_one,mul_one] at hh
  exact hh

theorem digit_pos (hq : 0 < q) (ha : a₁ ≠ 0) (hl : |(a₁:ℝ)| < q) (hc : n.Coprime q) :
    0 < (digit a₁ n q).natAbs := by
  have hi : (invN q n).Coprime q :=
    (ZMod.isUnit_iff_coprime ..).mp (by
      rw [invN_coe hq];exact FreeNumerator.unit_inv ((ZMod.isUnit_iff_coprime ..).mpr hc))
  exact Int.natAbs_pos.mpr (Levels.gap_ne hi (by decide : 0 < 1) ha (by simpa) 0)

theorem digit_mod (hq : 0 < q) (hc : n.Coprime q) (a : ℤ) :
    q ∣ edge a n (digit a n q).natAbs := by
  have hh : (n:ZMod q) * (digit a n q:ZMod q) = ↑a := by
    rw [digit,Levels.gap_mod,Nat.cast_one,one_mul,mul_left_comm,invN_mul hq hc,mul_one]
  rw [edge,← Int.natCast_dvd_natCast,Int.natCast_natAbs,dvd_abs,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_natAbs,mul_pow,sq_abs]
  push_cast
  rw [← mul_pow,hh,sub_self]

theorem arc_sum (hq : 0 < q) (hi : Row H I) (a : ℤ) (n : ℕ) :
    ‖oscillation I a n q‖ * (digit a n q).natAbs ≤ (q:ℝ) := by
  let x := Levels.turn q 1 a 0 (invN q n)
  have he (i : ℕ) : spin n q (a*i) = phase (i*x) := by
    simp only [spin,FreeNumerator.e,x,Levels.turn,Int.cast_zero,zero_div,add_zero]
    push_cast;congr 1;ring
  simp only [oscillation,he]
  rw [digit_size hq]
  have hh : ‖∑ i ∈ I, phase (i*x)‖ * circ x ≤ 1 := by linarith [hi.geometric x]
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) hh

end
end
end Collisions.Rise
