module

public import MixedCube.SwGoBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Recovering the full common divisor and the original progression -/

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
variable {p₃ p₄ : Badge}
variable {x₁ x₂ : Source} {z₃ z₄ : Destination}
namespace Bridge
variable (h : Bridge N K L D U E₀ p₃ q r c k e l)
include h
theorem common :
    (p₃.baseD*c).gcd (p₃.i*k*(p₃.j*l)) = p₃.i*p₃.j := by
  rw [Badge.baseD,mul_assoc (p₃.i*p₃.j),show p₃.i*k*(p₃.j*l) = p₃.i*p₃.j*(k*l) by ring,
    Nat.gcd_mul_left,h.cop.gcd_eq_one,mul_one]

theorem subcommon : (p₃.i*k).gcd (p₃.i*p₃.j) = p₃.i := by
  rw [Nat.gcd_mul_left,h.pick.2.2.1.gcd_eq_one,mul_one]

theorem co : (p₃.baseD*c).Coprime (q*e) := by
  have hq := (ratio_unit h.split.symm h.quotient).mpr h.tag.unit
  have hc := (Nat.coprime_mul_iff_left.mp (h.differs.units h.cop).1).2
  exact (hq.symm.mul_right h.coaux.symm).mul_left
    (hc.coprime_dvd_right (Nat.mul_dvd_mul (dvd_mul_right ..) (dvd_refl _)))

theorem progress : p₃.baseD*c ≡ p₃.i*k*(p₃.j*l) [MOD q*e] := by
  have hh := h.differs.congr.symm.of_dvd (show q*e ∣ q*r*e from
    Nat.mul_dvd_mul (dvd_mul_right ..) (dvd_refl _))
  rw [Badge.baseD,mul_assoc (p₃.i*p₃.j),show p₃.i*k*(p₃.j*l) = p₃.i*p₃.j*(k*l) by ring]
  exact hh.mul_left _

theorem jump_pos (hd : 0 ≤ D) (he : 0 < e) : 0 < jump p₃.b c k l p₃.dir := by
  rw [(jump_iff h.tag.sign).mp h.differs]
  have := lane_pos hd h.lane
  have := h.step
  positivity

theorem live (hd : 0 ≤ D) (he : 0 < e) :
    Live N K L D U E₀ e q (p₃.baseD*c) (p₃.i*k) (p₃.j*l) := by
  refine ⟨h.aux,h.lane,h.big,h.first,h.last,h.co,h.progress,?_,?_⟩
  · intro hm
    rw [Badge.baseD,mul_assoc (p₃.i*p₃.j),show p₃.i*k*(p₃.j*l) = p₃.i*p₃.j*(k*l) by ring] at hm
    have hh := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos h.tag.ip h.tag.jp) hm
    have hj := h.jump_pos hd he
    rw [jump,← Nat.cast_mul,← Nat.cast_mul,hh,sub_self,mul_zero] at hj
    exact (lt_irrefl _) hj
  rw [h.common,h.pick.1]
  exact h.tag.small

end Bridge

end
end
end Collisions.Switch
