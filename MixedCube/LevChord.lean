module

public import MixedCube.LevCollect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The common divisors of a difference of two frequencies -/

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
    {q r c d v u w p i j k l m n b g h e f : ℕ} {a a₁ a₂ k₁ k₂ o o' : ℤ}

variable {x₀ y₀ : (ZMod q)ˣ} {R₀ S₁ : Finset (ZMod q)ˣ}
variable {f₀ : ι → ℕ} {u₀ : ι → ℝ} {a₀ : ι → ℂ}
variable {b₁ b₂ : ℤ} {I₁ I₂ : Finset ℕ} {S₂ S₃ : Finset (ℕ × ℕ)} {f₂ : ℕ × ℕ → ℕ}
    {a₂' : ℕ × ℕ → ℂ} {i₁ i₂ : ℕ} {p₁ p₂ : ℕ × ℕ}

def chord (u v : ℕ) (a b : ℤ) (p : ℕ × ℕ) : ℤ := a*p.1*v + b*p.2*u

def pitch (u v : ℕ) (a b : ℤ) (p : ℕ × ℕ) := (chord u v a b p).toNat

theorem pitch_cast (hp : 0 ≤ chord u v a₁ a₂ p₁) :
    (pitch u v a₁ a₂ p₁:ℤ) = chord u v a₁ a₂ p₁ := Int.toNat_of_nonneg hp

theorem gcd_one_axis (hc : u.Coprime v) (he : (n:ℤ) = a₁*i*v + a₂*j*u) :
    Nat.gcd n u ∣ a₁.natAbs*i := by
  let d := Nat.gcd n u
  have hd : d ∣ u := Nat.gcd_dvd_right _ _
  have hx : (d:ℤ) ∣ a₁*i*v + a₂*j*u := he ▸ (Int.natCast_dvd.mpr
    (by simpa using (Nat.gcd_dvd_left n u)))
  have hy : (d:ℤ) ∣ a₁*i*v := (dvd_add_left (dvd_mul_of_dvd_right (by exact_mod_cast hd) _)).mp hx
  exact (hc.of_dvd_left hd).dvd_of_dvd_mul_right (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hy)

theorem chord_gcd (hc : u.Coprime v) (hq : q = (u*v)*r)
    (he : (n:ℤ) = chord u v a₁ a₂ p₁) :
    Nat.gcd q n ∣ (a₁.natAbs*p₁.1)*(a₂.natAbs*p₁.2)*r := by
  have hg : Nat.gcd q n ∣ Nat.gcd n (u*v)*r := by
    rw [← Nat.gcd_mul_right]
    exact Nat.dvd_gcd ((Nat.gcd_dvd_right ..).trans (dvd_mul_right ..))
      (hq ▸ Nat.gcd_dvd_left ..)
  rw [hc.gcd_mul] at hg
  exact hg.trans (mul_dvd_mul (mul_dvd_mul (gcd_one_axis hc he)
    (gcd_one_axis hc.symm (he.trans (add_comm ..)))) dvd_rfl)

structure Row (H : ℝ) (I : Finset ℕ) : Prop where
  pos : ∀ i ∈ I, 0 < i
  high : ∀ i ∈ I, (i:ℝ) ≤ H
  convex : ∀ i ∈ I, ∀ j ∈ I, ∀ k, i ≤ k → k ≤ j → k ∈ I

theorem Row.card (h : Row H I) (hp : 0 ≤ H) : (I.card:ℝ) ≤ H := by
  have he : I ⊆ Icc 1 ⌊H⌋₊ := fun i hi =>
    mem_Icc.mpr ⟨h.pos _ hi,Nat.le_floor (h.high _ hi)⟩
  have ht := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card he)
  simpa [Nat.card_Icc] using ht.trans (by simpa using Nat.floor_le hp : ((Icc 1 ⌊H⌋₊).card:ℝ) ≤ H)

end
end
end Collisions.Levels
