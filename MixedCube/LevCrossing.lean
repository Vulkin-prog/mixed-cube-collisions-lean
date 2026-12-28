module

public import MixedCube.LevPitchCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A pair of rows with integral slopes -/

namespace Collisions.Levels
open Finset Real Filter Complements Sampling.Cubes Amplification
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open Progressions (Ambient)
open FreeNumerator (Segment Logs phase box upto cover cover_mem cover_pos mem_box circ
  phase_add phase_sub phase_neg phase_norm phase_nat_mul)
open Complements.Central (tau)
variable {ι κ μ : Type*} {S T S₀ : Finset ι} {I J : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z : ℝ}
    {q r c d v u w p i j k l m n b g e f : ℕ} {a a₁ a₂ k₁ k₂ o o' : ℤ}

variable {x₀ y₀ : (ZMod q)ˣ} {R₀ S₁ : Finset (ZMod q)ˣ}
variable {f₀ : ι → ℕ} {u₀ : ι → ℝ} {a₀ : ι → ℂ}
variable {b₁ b₂ : ℤ} {I₁ I₂ : Finset ℕ} {S₂ S₃ : Finset (ℕ × ℕ)} {f₂ : ℕ × ℕ → ℕ}
    {a₂' : ℕ × ℕ → ℂ} {i₁ i₂ : ℕ} {p₁ p₂ : ℕ × ℕ}

structure Crossing (u v : ℕ) (a b : ℤ) (H A : ℝ) (I J : Finset ℕ) : Prop where
  up : 0 < u
  vp : 0 < v
  cop : u.Coprime v
  left : Row H I
  right : Row H J
  la : a ≠ 0
  rb : b ≠ 0
  ab : |(a:ℝ)| ≤ A
  bb : |(b:ℝ)| ≤ A
  big : 1 ≤ H

variable (h : Crossing u v a₁ a₂ H A I J)
include h

theorem Crossing.one : 1 ≤ A :=
  (show (1:ℝ) ≤ |(a₁:ℝ)| by exact_mod_cast Int.one_le_abs h.la).trans h.ab

theorem Crossing.plain : ((I ×ˢ J).card:ℝ) ≤ H^2 := by
  have hh := zero_le_one.trans h.big
  rw [card_product,Nat.cast_mul,sq]
  exact mul_le_mul (h.left.card hh) (h.right.card hh) (by positivity) hh

theorem Crossing.gcd (hp : p₁ ∈ I ×ˢ J) (hn : (n:ℤ) = chord u v a₁ a₂ p₁)
    (hq : q = (u*v)*r) (hr : 0 < r) :
    (Nat.gcd q n:ℝ) ≤ (A*H)^2*r := by
  obtain ⟨hl,ht⟩ := mem_product.mp hp
  have hg := chord_gcd h.cop hq hn
  have hh := h.left.pos _ hl
  have hi := h.right.pos _ ht
  have hj := Int.natAbs_pos.mpr h.la
  have hk := Int.natAbs_pos.mpr h.rb
  have ha := zero_le_one.trans h.one
  have hb := zero_le_one.trans h.big
  refine (Nat.cast_le.mpr (Nat.le_of_dvd (by positivity) hg)).trans ?_
  simpa [sq] using
    (mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul h.ab (h.left.high _ hl) (by positivity) ha)
      (mul_le_mul h.bb (h.right.high _ ht) (by positivity) ha)
      (by positivity) (by positivity)) (Nat.cast_nonneg r))

theorem Crossing.energy (hs : S₂ ⊆ I ×ˢ J)
    (hh : ∀ p ∈ S₂, 0 ≤ chord u v a₁ a₂ p)
    (ha : ∀ p ∈ S₂, ‖a₂' p‖ ≤ 1) (hm : ∀ p ∈ S₂, pitch u v a₁ a₂ p ∈ I₁) :
    ∑ i ∈ I₁, ‖collect S₂ (pitch u v a₁ a₂) a₂' i‖^2 ≤
      (1+2*A*H/u)*S₂.card := by
  have he := zero_le_one.trans h.big
  have hn := zero_le_one.trans h.one
  apply collect_energy ha hm _ (by positivity)
  intro i _
  exact (pitch_count h.up h.rb h.cop h.la h.left hs hh he i).trans (by gcongr; exact h.ab)

end
end
end Collisions.Levels
