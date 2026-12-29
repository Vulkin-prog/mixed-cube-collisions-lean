module

public import MixedCube.SwMoving
public import MixedCube.ModInverse
public import MixedCube.StepVariation
public import FreeNumerator.Reciprocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Reciprocity at the first square and its exact remainder -/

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
variable {S₄ : ℕ → Finset (ℕ × ℕ)} {A₄ : ℕ → ℕ × ℕ → ℂ}
variable {J₄ : ℕ → ℕ → ℕ → Finset ℕ}
open Marked (invN invN_mul invN_coe spin spin_norm spin_crt spin_replace phase_motion)
open Progressions (Thin)
variable {σ₀ τ₀ a₀' η₀ : ℤ} {b₀' y₁ y₂ y₃ c₂ c₃ t₄ e₃ q₀ q₁ q₂ : ℕ}
variable {F₀ G₀ U₀ V₀ : ℕ → ℂ} {K₀ L₂ R₁ Y₁ N₂ : ℝ}

theorem spin_ch (hp : 0 < q) (u : ℕ) (s : ℤ) :
    spin u q s = ch q ((s:ZMod q)*(u:ZMod q)⁻¹) := by
  rw [spin,← ch_int hp,Int.cast_mul,Int.cast_natCast,invN_coe hp]

theorem invN_down (hp : 0 < q) (hc : u.Coprime q) (hd : d ∣ q) :
    (u:ZMod d)*invN q u = 1 := by
  simpa only [map_one,map_mul,map_natCast] using congrArg (ZMod.castHom hd (ZMod d)) (invN_mul hp hc)

theorem reciprocity (hn : 0 < n) (hq : 0 < q) (hc : n.Coprime q) (s : ℤ) :
    spin n q s = phase ((s:ℝ)/(n*q)) * spin q n (-s) := by
  have he : (q:ℤ) ∣ (n:ℤ)*invN q n - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast;rw [invN_mul hq hc,sub_self]
  obtain ⟨t,ht⟩ := he
  have hh : (t:ZMod n) = -(invN n q:ZMod n) := by
    have hu := (ZMod.isUnit_iff_coprime q n).mpr hc.symm
    apply hu.mul_right_inj.mp
    have he := congrArg (Int.cast (R:=ZMod n)) ht
    push_cast at he
    rw [ZMod.natCast_self,zero_mul,zero_sub] at he
    rw [mul_neg,invN_mul hn hc.symm,he]
  have hw : spin q n (-s) = FreeNumerator.e n (s*t) := by
    unfold spin
    apply e_eq_of_mod hn
    push_cast
    rw [hh];ring
  have hr : (n:ℝ)*invN q n - 1 = q*(t:ℝ) := by exact_mod_cast ht
  rw [hw,spin,FreeNumerator.e,FreeNumerator.e,← phase_add]
  push_cast
  congr 1
  field_simp
  linear_combination (s:ℝ)*hr

theorem swap_error (hn : 0 < n) (hq : 0 < q) (hc : n.Coprime q) (s : ℤ) :
    ‖spin n q s - spin q n (-s)‖ ≤ 8*|(s:ℝ)|/(n*q) := by
  rw [reciprocity hn hq hc,← sub_one_mul,norm_mul,spin_norm,mul_one]
  refine (phase_motion _).trans_eq ?_
  rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)*q),mul_div_assoc]

end
end
end Collisions.Switch
