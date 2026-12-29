module

public import MixedCube.SwGoInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The two inverse phases of the switched congruence -/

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

def Differs (b c k l q r e : ℕ) (σ : ℤ) := (b:ℤ)*c-k*l = σ*q*r*e

def rate (w c₀ y : ℕ) (a : ℤ) := -a * invN w (c₀*(c₀*y))

theorem Differs.image (h : Differs b c k l q r e σ₀) (hw : 0 < w) (hc : 0 < c)
    (hq : q.Coprime (w*c)) :
    ((k*l:ℕ):ZMod c) * (↑(invN (w*c) q:ℤ)) =
      ((-σ₀*r*e:ℤ) : ZMod c) := by
  have he := congrArg (Int.cast (R:=ZMod c)) (show (b:ℤ)*c-k*l = σ₀*q*r*e from h)
  push_cast at he ⊢
  rw [ZMod.natCast_self,mul_zero,zero_sub] at he
  have hh := invN_down (Nat.mul_pos hw hc) hq (dvd_mul_left ..)
  rw [← neg_neg ((k:ZMod c)*l),he]
  calc
    _ = -(σ₀:ZMod c)*r*e*((q:ZMod c)*↑(invN (w*c) q)) := by ring
    _ = _ := by rw [hh,mul_one]

theorem Differs.phases (h : Differs b c k l q r e σ₀) (hw : 0 < w) (hc : 0 < c)
    (hq : q.Coprime (w*c)) (hu : w.Coprime c) (hk : (k*l).Coprime c)
    (hx : (c:ZMod w) = c₀) (hy : (q:ZMod w) = c*y₁) (a : ℤ) (i : ℕ) :
    spin q (w*c) (-(a*i)) = rational (rate w c₀ y₁ a) w i * sound c k w r e l (σ₀*a) i := by
  have hp := Nat.mul_pos hw hc
  have hh := invN_down hp hq (dvd_mul_right ..)
  have he : (q:ZMod w) * (↑(invN (w*c) q:ℤ)) = ((1:ℤ):ZMod w) := by push_cast;exact hh
  have hu' := hu.symm.mul_left (Nat.coprime_mul_iff_right.mp hq).1
  have hs := spin_crt hw hc hu' (hu.mul_left hk) he (h.image hw hc hq) (-(a*i))
  have hz : ((c*q:ℕ):ZMod w) = ↑(c₀*(c₀*y₁)) := by simp only [Nat.cast_mul,hy,hx]
  rw [spin,hs,spin_replace hw hz,mul_one]
  congr 1
  · rw [rate,rational,spin,FreeNumerator.e]
    push_cast;congr 1;ring
  have h₁ := (ZMod.isUnit_iff_coprime ..).mpr hu
  have h₂ := (ZMod.isUnit_iff_coprime ..).mpr (Nat.coprime_mul_iff_left.mp hk).1
  have h₃ := (ZMod.isUnit_iff_coprime ..).mpr (Nat.coprime_mul_iff_left.mp hk).2
  rw [spin_ch hc,sound]
  push_cast
  rw [FreeNumerator.inv_times h₁ (h₂.mul h₃),FreeNumerator.inv_times h₂ h₃,FreeNumerator.inv_times h₁ h₃]
  congr 1;ring

end
end
end Collisions.Switch
