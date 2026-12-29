module

public import MixedCube.TrSmallRange
public import Windows.LogPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Theorem 1.3 and the stronger power estimate -/

namespace Collisions.Transfer
open Finset Real Filter Progressions
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open FreeNumerator (Segment Logs Scale box upto cover cover_mem cover_pos mem_box mem_upto card_box dyads)
open FreeNumerator.HB (Fn ones ones_at)
open FreeNumerator.Conduct (chiDelta)
open Complements.Central (tau Cover in_box)
open PrimeVariance (DC)
variable {ι κ : Type*} {S : Finset ι} {I J R₀ : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z μ η γ ρ σ τ₀ u v : ℝ}
    {q r c d a b i j k l m n p e h o : ℕ} {a₁ a₂ : ℤ}
    {f g f₁ f₂ g₁ g₂ : Fn} {α β : ℕ → ℂ}
    {T T₁ T₂ : Test} {w w' : ℝ × ℕ} {χ : DC q}
variable {a₀ b₀ : ι → Fn} {t₀ : ι → ℝ × ℕ} {u₀ v₀ : ι → ℝ} {S₁ : Finset (ι → ℝ × ℕ)}
variable {h₁ h₂ : ℕ} {S₂ S₃ : Finset ℕ}
    {B₁ B₂ D₁ D₂ E₁ E₂ : ℝ} {a₃ a₄ : ℤ} {F₀ G₀ : ℕ → ℝ}
variable {μ₀ η₀ ε₀ : ℝ}
variable {φ φ₁ φ₂ : ℝ → ℕ → ℕ → ℂ} {χ₁ χ₂ : DC q}
variable {v₁ v₂ : ι → ℝ} {a₁' : ι → Fn}
open FreeNumerator.HB (muSmall logWeight truncation row Slot)
open scoped ArithmeticFunction
open FreeNumerator.Conduct (pool mem_pool window in_window)
open DirichletCharacter (conductor conductor_one)
open FreeNumerator (delta)
open PrimeVariance.Mixed (SharpTwists centred pole)
variable {ψ ψ₁ ψ₂ : ℝ → ℝ → ℕ → ℕ → ℝ} {β₁ β₂ : ℝ} {g₀ : ℝ → ℝ → ℝ}

/-- Both maximal discrepancies have the same admissible height exponent,
short interval exponent, and power saving. -/
theorem primes_power (hl : 0 < η) (hu : η < 1/19200) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ X : ℝ, 3 ≤ X →
      maximal psiDiscrepancy X η κ ≤ C*X^(-κ) ∧
      maximal piDiscrepancy X η κ ≤ C*X^(-κ) := by
  obtain ⟨γ,σ,B,hg,hs,hb,h⟩ := (psi_saving hl hu).bound hl
  obtain ⟨u,v,D,hh,hv,hd,h'⟩ := (pi_saving hl hu).bound hl
  let δ := min (min γ (σ/2)) (min u (v/2))
  have h₁ : δ ≤ min γ (σ/2) := min_le_left ..
  have h₂ : δ ≤ min u (v/2) := min_le_right ..
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₁
  obtain ⟨h₅,h₆⟩ := le_min_iff.mp h₂
  refine ⟨δ,2*B+2*D,by unfold δ;positivity,by positivity,?_⟩
  intro X hx
  have hp : 0 < X := by linarith
  exact ⟨(h.maximal psi_prefix hb h₃ (by linarith) hx).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),
    (h'.maximal pi_prefix hd h₅ (by linarith) hx).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩

theorem to_log (hd : 0 < δ) (hc : 0 < C) (ha : 0 < A) :
    ∃ D : ℝ, 0 < D ∧ ∀ X : ℝ, 3 ≤ X → C*X^(-δ) ≤ D/(Real.log X)^A := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp ((EHWindow.power_beats_log hd C A).and
    (eventually_ge_atTop (3:ℝ)))
  have hp := (ht T le_rfl).2
  have hl : 0 < Real.log T := Real.log_pos (by linarith)
  refine ⟨1+C*Real.log T^A,by positivity,?_⟩
  intro X hx
  have hx' : 1 ≤ X := by linarith
  have hX : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  rw [Real.rpow_neg hX.le,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  rcases le_total T X with hh|hh
  · exact (ht X hh).1.trans (le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_right (by positivity)))
  have hs := Real.rpow_le_rpow hL.le (Real.log_le_log hX hh) ha.le
  exact (mul_le_mul_of_nonneg_left hs hc.le).trans ((le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx' hd.le)))

/-- Theorem 1.3. Maximize over the permitted unit lifts and all real intervals (s,t]
separately at each modulus. The numerator for the prime count uses the actual number
of primes in the interval. -/
theorem theorem_1_3 (hl : 0 < η) (hu : η < 1/19200) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 3 ≤ X →
      maximal psiDiscrepancy X η κ ≤ C/(Real.log X)^A ∧
      maximal piDiscrepancy X η κ ≤ C/(Real.log X)^A := by
  obtain ⟨κ,C,hk,hc,h⟩ := primes_power hl hu
  refine ⟨κ,hk,?_⟩
  intro A ha
  obtain ⟨D,hd,hh⟩ := to_log hk hc ha
  exact ⟨D,hd,fun X hx => ⟨(h X hx).1.trans (hh X hx),(h X hx).2.trans (hh X hx)⟩⟩

end
end
end Collisions.Transfer
