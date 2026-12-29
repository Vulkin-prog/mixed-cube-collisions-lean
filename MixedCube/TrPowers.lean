module

public import MixedCube.TrEnergy
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Removal of higher prime powers with no restriction on the chosen class -/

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

open ArithmeticFunction (vonMangoldt_nonneg vonMangoldt_le_log vonMangoldt_apply_prime)

def residuePower (n : ℕ) := if n.Prime then (0:ℝ) else Λ n

theorem residuePower_nn (n : ℕ) : 0 ≤ residuePower n := by
  unfold residuePower
  split
  · exact le_rfl
  exact vonMangoldt_nonneg

theorem residuePower_log (hx : Ambient X ε) (n : ℕ) (hn : n ∈ upto X) : residuePower n ≤ X^ε := by
  have hp := hx.xp
  obtain ⟨hl,hu⟩ := (mem_upto hp.le).mp hn
  unfold residuePower
  split
  · positivity
  exact vonMangoldt_le_log.trans ((Real.log_le_log (by positivity) (show (n:ℝ) ≤ 2*X by linarith)).trans
    (by linarith [hx.logs.l]))

def theta (I : Finset ℕ) : ℝ := ∑ n ∈ I with n.Prime, Real.log n

theorem power_sum (I : Finset ℕ) :
    ∑ n ∈ I, residuePower n = (∑ n ∈ I, Λ n) - theta I := by
  rw [theta,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  unfold residuePower
  split
  · next hn => rw [vonMangoldt_apply_prime hn,sub_self]
  rw [sub_zero]


theorem power_second (hx : Ambient X ε) (hl : 0 ≤ η) :
    ∑ q ∈ upto (level X η), √(energy (upto X) residuePower q) ≤ X^(3/4+η+3*ε) := by
  have hp := hx.xp
  have hy : Cover X (level X η) (1/2+η) := hx.pow _
  have ht : Cover X (∑ n ∈ upto X, residuePower n) (ε+1/2+ε) := by
    refine ⟨sum_nonneg fun n _ => residuePower_nn n,?_⟩
    rw [power_sum]
    have h := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx.one
    rw [Real.sqrt_eq_rpow] at h
    have hg : Cover X (Real.log X) ε := ⟨Real.log_nonneg hx.one,by
      linarith [Real.log_le_log hp (show X ≤ 2*X by linarith),hx.logs.l]⟩
    exact (le_abs_self _).trans (h.trans (((hx.c2.mul (hx.pow _) hp).mul hg hp).le))
  refine le_of_sq_le_sq ?_ (by positivity)
  have hz := hx.pow ε
  refine (energy_cost hx hy.nn residuePower_nn (residuePower_log hx)).trans ?_
  refine (hy.mul (ht.mul (hx.pair (hy.mul hz hp) (hz.mul ht hp)) hp) hp).le.trans ?_
  rw [← Real.rpow_mul_natCast hp.le]
  apply hx.order
  push_cast
  rcases le_total (1/2+η+ε) (ε+(ε+1/2+ε)) with h|h
  · rw [max_eq_right h];linarith
  rw [max_eq_left h];linarith [hx.pos]

theorem power_loss (hl : 0 < η) (hu : η < 1/19200) :
    ∀ᶠ X : ℝ in atTop, ∑ q ∈ upto (level X η), √(energy (upto X) residuePower q) ≤ X^(0.9:ℝ) := by
  filter_upwards [ambient_eventually (by norm_num : (0:ℝ) < 1/10^6) le_rfl] with X hx
  exact (power_second hx hl.le).trans (hx.order (by linarith))

end
end
end Collisions.Transfer
