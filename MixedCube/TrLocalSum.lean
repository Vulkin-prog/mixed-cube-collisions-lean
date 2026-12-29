module

public import MixedCube.TrLocalPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Reindexing the shifted divisor sum over two complementary factors -/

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

def shifted (j d : ℕ) (n : ℕ) : ℂ := divisor j (d*n)

theorem divisor_succ (j n : ℕ) : divisor (j+1) n = ∑ a ∈ n.divisors, divisor j (n/a) := by
  rw [divisor,pow_succ',ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => ones a * (ones^j) b)]
  exact sum_congr rfl fun a ha => by rw [ones_at (Nat.pos_of_mem_divisors ha),one_mul];rfl

theorem local_reindex (hd : 0 < d) (hm : 0 < m) (g : ℕ → ℂ) :
    ∑ a ∈ (d*m).divisors, g (d*m/a) =
      ∑ b ∈ d.divisors, ∑ u ∈ m.divisors with u.Coprime b, g (b*(m/u)) := by
  have he : ∑ z ∈ localPairs d m, g (z.1*(m/z.2)) =
      ∑ b ∈ d.divisors, ∑ u ∈ m.divisors with u.Coprime b, g (b*(m/u)) := by
    simp only [localPairs,sum_filter,sum_product]
  rw [← he]
  symm
  refine sum_bij' (fun z _ => d/z.1*z.2) (fun a _ => (d / a.gcd d,a / a.gcd d))
    ?_ (fun _ => local_reverse hd hm) ?_ ?_ ?_
  · rintro ⟨b,a⟩ h
    obtain ⟨hb,ha,_⟩ := mem_pairs.mp h
    exact Nat.mem_divisors.mpr ⟨⟨_,(local_mul hb ha).symm⟩,(Nat.mul_pos hd hm).ne'⟩
  · rintro ⟨b,a⟩ h
    obtain ⟨hb,_,hp⟩ := mem_pairs.mp h
    simp only [local_gcd hb hp,Nat.div_div_self (Nat.dvd_of_mem_divisors hb) hd.ne',
      Nat.mul_div_cancel_left _ (Nat.pos_of_mem_divisors (quotient_member hb))]
  · intro a _
    rw [Nat.div_div_self (Nat.gcd_dvd_right ..) hd.ne',
      Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
  rintro ⟨b,a⟩ h
  obtain ⟨hb,ha,_⟩ := mem_pairs.mp h
  exact congrArg g (Nat.div_eq_of_eq_mul_right (Nat.mul_pos
    (Nat.pos_of_mem_divisors (quotient_member hb)) (Nat.pos_of_mem_divisors ha))
      (local_mul hb ha).symm).symm

theorem shifted_succ (hd : 0 < d) (hm : 0 < m) (j : ℕ) :
    shifted (j+1) d m = ∑ b ∈ d.divisors, ∑ t ∈ b.divisors, (moebius t:ℂ) *
      ∑ u ∈ m.divisors with t ∣ u, shifted j b (m/u) := by
  rw [shifted,divisor_succ,Complex.ofReal_sum,local_reindex hd hm (fun n => (divisor j n:ℂ))]
  exact sum_congr rfl fun b hb => sieve_identity (Nat.pos_of_mem_divisors hb)
    m.divisors (fun u => shifted j b (m/u))

end
end
end Collisions.Transfer
