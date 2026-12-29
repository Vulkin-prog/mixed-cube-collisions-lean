module

public import MixedCube.TrUnit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The local divisor identity by classifying the first factor by its gcd -/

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
variable {v₂ : ι → ℂ} {b₁ : ι → ℕ} {u₁ : ι → ℕ → ℂ} {ψ₀ : ℕ → ℂ}
open ArithmeticFunction (moebius)

def localPairs (d m : ℕ) :=
  (d.divisors ×ˢ m.divisors).filter fun z => z.2.Coprime z.1

theorem mem_pairs : (b,a) ∈ localPairs d m ↔
    b ∈ d.divisors ∧ a ∈ m.divisors ∧ a.Coprime b := by
  rw [localPairs,mem_filter,mem_product,and_assoc]

theorem quotient_member (hb : b ∈ d.divisors) : d/b ∈ d.divisors :=
  Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hb),
    Nat.ne_zero_of_mem_divisors hb⟩

theorem local_mul (hb : b ∈ d.divisors) (ha : a ∈ m.divisors) :
    d/b*a*(b*(m/a)) = d*m := by
  rw [show d/b*a*(b*(m/a)) = d/b*b*(a*(m/a)) by ring,
    Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hb),
    Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]

theorem local_gcd (hb : b ∈ d.divisors) (hp : a.Coprime b) :
    (d/b*a).gcd d = d/b := by
  calc
    _ = (d/b*a).gcd (d/b*b) := by rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hb)]
    _ = _ := by rw [Nat.gcd_mul_left,hp.gcd_eq_one,mul_one]

theorem local_reverse (hd : 0 < d) (hm : 0 < m) (ha : a ∈ (d*m).divisors) :
    (d / a.gcd d, a / a.gcd d) ∈ localPairs d m := by
  have ht := Nat.gcd_pos_of_pos_right a hd
  have hc := Nat.coprime_div_gcd_div_gcd ht
  refine mem_pairs.mpr ⟨quotient_member (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,hd.ne'⟩),
    Nat.mem_divisors.mpr ⟨hc.dvd_of_dvd_mul_left ?_,hm.ne'⟩,hc⟩
  apply (Nat.mul_dvd_mul_iff_left ht).mp
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),← mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
  exact Nat.dvd_of_mem_divisors ha

end
end
end Collisions.Transfer
