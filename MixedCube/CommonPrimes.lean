module

public import MixedCube.StageDyads
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A common pool of primes avoiding the representative -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ μ : Type*} {s₀ t₀ : Finset ι} {f : ι → κ} {g₀ : ι → μ}
  {a b c d p q r s t u v g k l m n z e j h : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ S ρ : ℝ} {p₀ m₀ i₀ j₀ : ℕ}

variable {w : Stage} {e₁ e₂ e₃ : Link} {z₁ z₂ : Atom} {F ξ γ : ℤ → ℂ}
  {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
  {m₁ m₂ n₁ n₂ q₁ q₂ p₁ p₂ r₁ r₂ j₁ j₂ k₁ k₂ b₁ b₂ : ℤ}


namespace Stage

def primes (w : Stage) := (FreeNumerator.Amp.pool w.L).image (fun n : ℕ => (n:ℤ))
def pool (w : Stage) := w.primes.filter fun p => ¬ p ∣ w.a

theorem pool_prime (hp : p ∈ w.pool) : Prime p ∧ w.L < (p:ℝ) ∧ (p:ℝ) ≤ 64*w.L := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_filter.mp hp).1
  have ha := FreeNumerator.Amp.pool_amp w.lone (le_refl w.L)
  rw [Int.cast_natCast,Nat.prime_iff_prime_int.symm]
  exact ⟨ha.prime i hi,ha.large i hi,ha.small i hi⟩

theorem pool_ne (hp : p ∈ w.pool) : ¬ p ∣ w.a := (mem_filter.mp hp).2

theorem pool_pos (hp : p ∈ w.pool) : 0 < p :=
  Int.cast_pos.mp (w.lp.trans (pool_prime hp).2.1)

theorem pool_le (hp : p ∈ w.pool) : |(p:ℝ)| ≤ 64*w.L := by
  rw [abs_of_pos (w.lp.trans (pool_prime hp).2.1)]
  exact (pool_prime hp).2.2

theorem pool_large (hp : p ∈ w.pool) : w.L < |(p:ℝ)| :=
  (pool_prime hp).2.1.trans_le (le_abs_self _)

theorem pool_ways (f : ι → ℤ) (hf : ∀ i ∈ s₀, f i ∈ w.pool) :
    Ways s₀ f (192*w.L) := by
  rw [show 192*w.L = 3*(64*w.L) by ring]
  exact ways_abs _ (by linarith [w.lone]) fun i hi => pool_le (hf i hi)

variable (w : Stage)

theorem enough : w.L ≤ (w.pool.card:ℝ)*w.x := by
  have ht := FreeNumerator.Amp.pool_card (by linarith [w.reserve.large] : 64 ≤ w.L)
  have hc : w.primes.card = (FreeNumerator.Amp.pool w.L).card :=
    card_image_of_injective _ Int.ofNat_injective
  rw [← hc] at ht
  have hh : ((w.primes.filter fun p => p ∣ w.a).card:ℝ) ≤ 2*w.x := by
    refine (signed_ways (S := w.primes.filter fun p => p ∣ w.a) w.budget id w.ne
      (w.a_le.trans (w.ymono (by decide))) (fun _ hi => (mem_filter.mp hi).2)).finish ?_
    exact fun _ _ _ _ he => he
  have he : (w.primes.card:ℝ) =
      (w.primes.filter fun p => p ∣ w.a).card + (w.pool.card:ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (s := w.primes) (fun p => p ∣ w.a)).symm
  have hl : Real.log w.L ≤ w.x := (Real.log_le_log w.lp w.ly).trans
    (by linarith [w.log,Real.log_nonneg w.yone])
  have ht' := ht.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  rw [he] at ht'
  linarith [mul_le_mul_of_nonneg_right hh w.xp.le,w.power 2 (by decide),w.lp]

end Stage

end
end
end Collisions.Bilinear
