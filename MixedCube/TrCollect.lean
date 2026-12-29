module

public import MixedCube.TrTotal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Summing the shifts and the gcds without losing the saving -/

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
    {q r c d a b i j k l m n p e o : ℕ} {a₁ a₂ : ℤ}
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
open FreeNumerator (sum_pos_bound sieve_identity mu_bound split_factors sum_upto_mul upto_pos)
open FreeNumerator.Conduct (lift_sum twistI)
variable {v₃ : ι → ℂ} {b₁ : ι → ℕ} {u₁ : ι → ℕ → ℂ} {ψ₀ : ℕ → ℂ}
open ArithmeticFunction (moebius)
open Terms (Valid)
variable {E₀ : Terms ι} {G : ℕ → Terms ι}

namespace Slack
variable (h : Slack X ε η θ γ σ C ρ j)
include h

theorem per_gcd (hj : 0 < j) (hd : d ∈ upto (level X η)) :
    ∑ q ∈ upto (level X η/d), gcdTotal j X (X^ρ) (d*q) d ≤ X^(1-7*ρ)/d := by
  obtain ⟨ι,G,hG⟩ := local_identity hj
  have hp := h.xp
  have hd' := (h.level_div hd).1
  have h₀ := scaled_cost hd' (hG _ hd') (h.one_shift hd) (by positivity)
  have hy : level X η/d ≤ level X η := div_le_self (zero_le_one.trans h.span_level.1)
    (by exact_mod_cast hd')
  have ht (q : ℕ) (hq : q ∈ upto (level X η/d)) : tau q ≤ X^ε :=
    h.divisor_size (Ioc_subset_Ioc le_rfl (Nat.floor_mono hy) hq)
  refine (gcd_cost hp.le (Real.one_le_rpow h.one h.gain.le) hd' ht (by positivity) h₀).trans ?_
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hz := h.pow ε
  have hw : Cover X (tau d) ε := ⟨Nat.cast_nonneg _,h.divisor_size hd⟩
  have hh : Cover X (tau d ^ (2*(j-1))) (ε*(2*j:ℝ)) := by
    refine (hw.nat _ hp).weaken h.one (mul_le_mul_of_nonneg_left ?_ h.pos.le)
    exact_mod_cast Nat.mul_le_mul_left 2 (Nat.sub_le j 1)
  have hc := ((h.fix (c:=3) (by norm_num) (by norm_num)).mul hz hp).mul ((h.pow ρ).nat 3 hp) hp
  exact ((hc.mul (h.c2.mul (hh.mul (h.pow (1-12*ρ)) hp) hp) hp).weaken h.one
    (by push_cast;linarith [h.cost,h.pos,h.gain])).le

theorem collect (hj : 0 < j) : divisorTotal j X η ρ ≤ X^(1-6*ρ) := by
  have hp := h.xp
  rw [divisor_order hp]
  refine (sum_le_sum (fun _ hd => h.per_gcd hj hd)).trans ?_
  simp only [div_eq_mul_inv,← mul_sum]
  have hz := h.logs.harmonic (h.span_level.2.trans (by linarith : X ≤ 2*X))
  exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans
    (((h.pow _).mul (h.pow ε) hp).weaken h.one (by linarith [h.ep,h.pos])).le

end Slack

end
end
end Collisions.Transfer
