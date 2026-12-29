module

public import MixedCube.TrMangoldt
public import FreeNumerator.RestorationMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A common bill for putting back nonprincipal characters -/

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

theorem phi_density (hx : Ambient X ε) (hy : Y ≤ 2*X) :
    ∑ q ∈ upto Y, (q.totient:ℝ)⁻¹ ≤ (X^ε)^2 * X^ε := by
  by_cases hp : Y < 0
  · have := hx.xp
    simp only [FreeNumerator.upto,Nat.floor_of_nonpos hp.le,Ioc_self,sum_empty]
    positivity
  have hh (q : ℕ) (hq : q ∈ upto Y) :
      (q.totient:ℝ)⁻¹ ≤ (X^ε)^2 * (q:ℝ)⁻¹ := by
    obtain ⟨hl,hu⟩ := (mem_upto (not_lt.mp hp)).mp hq
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm,← div_eq_mul_inv]
    exact hx.logs.phi hl (hu.trans hy)
  refine (sum_le_sum hh).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hx.logs.harmonic hy) (sq_nonneg _)

def TwistBound (f : Fn) (X Y W B : ℝ) :=
  ∀ q ∈ upto Y, ∀ χ : DC q, χ ≠ 1 → (χ.conductor:ℝ) ≤ W →
    ∀ y : ℝ, 0 ≤ y → y ≤ X → ‖readChar (probe (upto y) f) χ‖ ≤ B

theorem TwistBound.term (h₀ : TwistBound f X Y W B) (hw : 1 ≤ W) (hb : 0 ≤ B)
    (hq : q ∈ upto Y) (hl : 0 ≤ y) (hu : y ≤ X) :
    charge (probe (upto y) f) (window 1 W) q ≤ (q.totient:ℝ)⁻¹ * (W^2*B) := by
  have hp := FreeNumerator.upto_pos hq
  have : NeZero q := ⟨hp.ne'⟩
  refine mul_le_mul_of_nonneg_left (le_trans ?_
    (mul_le_mul_of_nonneg_right (FreeNumerator.Weights.low_count hp (zero_le_one.trans hw)) hb))
    (by positivity)
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun χ hχ => ?_
  obtain ⟨ha,hb⟩ := (in_window (Nat.pos_of_ne_zero χ.conductor_ne_zero)).mp (mem_pool.mp hχ)
  exact h₀ q hq χ (fun he => by simp [he,conductor_one] at ha) hb y hl hu

end
end
end Collisions.Transfer
