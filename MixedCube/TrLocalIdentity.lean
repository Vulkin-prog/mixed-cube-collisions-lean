module

public import MixedCube.TrLocalTerms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The full shifted divisor identity, with explicit support and coefficient mass -/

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
open Terms (Valid)
variable {E₀ : Terms ι} {G : ℕ → Terms ι}

namespace Terms

theorem step_size (hd : 0 < d) (hj : 0 < j) (h : ∀ b : ℕ, 0 < b → Valid j b (G b)) :
    ((step G d).indices.card:ℝ) ≤ tau d ^ (2*(j+1-1)) := by
  simp only [step,card_sigma,Nat.cast_sum,card_product,Nat.cast_mul]
  have hb (b : ℕ) (hb : b ∈ d.divisors) :
      (b.divisors.card:ℝ)*((G b).indices.card:ℝ) ≤ tau d * tau d ^ (2*(j-1)) := by
    have hh : tau b ≤ tau d := Nat.cast_le.mpr <| card_le_card <|
      Nat.divisors_subset_of_dvd hd.ne' (Nat.dvd_of_mem_divisors hb)
    exact mul_le_mul hh (((h _ (Nat.pos_of_mem_divisors hb)).size).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hh _)) (by positivity) (Nat.cast_nonneg _)
  refine (sum_pos_bound hb).trans_eq ?_
  rw [show 2*(j+1-1) = 2*(j-1)+1+1 by omega,pow_succ',pow_succ']
  rfl

theorem step_eval (hd : 0 < d) (hm : 0 < m) (h : ∀ b : ℕ, 0 < b → Valid j b (G b)) :
    shifted (j+1) d m = ∑ z ∈ (step G d).indices,
      (step G d).coeff z * copyDiv (j+1) ((step G d).offset z) m := by
  rw [shifted_succ hd hm]
  simp only [step,sum_sigma,sum_product]
  refine sum_congr rfl fun b hb => sum_congr rfl fun a ha => ?_
  have hi := h b (Nat.pos_of_mem_divisors hb)
  have he (u : ℕ) (hu : u ∈ m.divisors.filter (a ∣ ·)) :=
    hi.eval (m/u) (Nat.pos_of_mem_divisors (quotient_member (mem_filter.mp hu).1))
  rw [sum_congr rfl he,sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum,copy_next (Nat.pos_of_mem_divisors ha) hm,mul_assoc]

end Terms

/-- At most τ(d)^(2(j−1)) signed copies of the original divisor function.
Every shift divides d^(j−1), even before collecting equal terms. -/
theorem local_identity (hj : 0 < j) :
    ∃ (ι : Type) (G : ℕ → Terms ι), ∀ d : ℕ, 0 < d → Valid j d (G d) := by
  induction j, hj using Nat.le_induction with
  | base => exact ⟨Unit,fun _ => Terms.base,fun _ => Terms.first⟩
  | succ k hk ih =>
    obtain ⟨ι,G,h⟩ := ih
    refine ⟨Terms.Next ι,Terms.step G,fun d hd => ⟨Terms.step_size hd hk h,
      Terms.step_factors hk h d,Terms.step_weight h d,?_⟩⟩
    exact fun _ hm => Terms.step_eval hd hm h

end
end
end Collisions.Transfer
