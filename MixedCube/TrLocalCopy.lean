module

public import MixedCube.TrLocalSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A multiple in the first factor and a shift in the remaining factors -/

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
open FreeNumerator (sum_pos_bound sieve_identity mu_bound split_factors sum_upto_mul upto_pos)
open FreeNumerator.Conduct (lift_sum twistI)
variable {v₃ : ι → ℂ} {b₁ : ι → ℕ} {u₁ : ι → ℕ → ℂ} {ψ₀ : ℕ → ℂ}
open ArithmeticFunction (moebius)

def copyDiv (j b m : ℕ) : ℂ := if b ∣ m then ↑(divisor j (m/b)) else 0

def choices (m t c : ℕ) := (m.divisors.filter (t ∣ ·)).filter fun a => c ∣ m/a

theorem mem_choices : a ∈ choices m r c ↔ a ∈ m.divisors ∧ r ∣ a ∧ a*c ∣ m := by
  rw [choices,mem_filter,mem_filter,and_assoc]
  exact and_congr_right fun h => and_congr_right fun _ =>
    Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mem_divisors h)

theorem choices_mul (ha : a ∈ choices m r c) : r*c ∣ m := by
  obtain ⟨_,hr,hd⟩ := mem_choices.mp ha
  exact dvd_trans (Nat.mul_dvd_mul_right hr c) hd

theorem copy_next (hr : 0 < r) (hm : 0 < m) (j c : ℕ) :
    ∑ a ∈ m.divisors with r ∣ a, copyDiv j c (m/a) = copyDiv (j+1) (r*c) m := by
  simp only [copyDiv,← sum_filter]
  change ∑ a ∈ choices m r c, (divisor j (m/a/c):ℂ) = _
  split
  next hd =>
    rw [divisor_succ,Complex.ofReal_sum]
    symm
    refine sum_bij' (fun u _ => r*u) (fun a _ => a/r) ?_ ?_ ?_ ?_ ?_
    · intro u hu
      have hh := (Nat.dvd_div_iff_mul_dvd hd).mp (Nat.dvd_of_mem_divisors hu)
      rw [mul_right_comm] at hh
      exact mem_choices.mpr ⟨Nat.mem_divisors.mpr
        ⟨dvd_trans (dvd_mul_right ..) hh,hm.ne'⟩,dvd_mul_right ..,hh⟩
    · intro a ha
      obtain ⟨_,ht,h⟩ := mem_choices.mp ha
      refine Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hd).mpr ?_,
        (Nat.pos_of_mem_divisors (quotient_member (Nat.mem_divisors.mpr ⟨hd,hm.ne'⟩))).ne'⟩
      rw [mul_right_comm,Nat.mul_div_cancel' ht]
      exact h
    · exact fun _ _ => Nat.mul_div_cancel_left _ hr
    · exact fun _ ha => Nat.mul_div_cancel' (mem_choices.mp ha).2.1
    intro u _
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_right_comm]
  next h =>
    exact sum_eq_zero fun _ ha => (h (choices_mul ha)).elim

end
end
end Collisions.Transfer
