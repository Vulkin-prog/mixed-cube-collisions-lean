module

public import MixedCube.ActiveModes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Zero and nonzero frequencies with the two choices of majorant -/

namespace Collisions.Pairs
open Finset PrimeVariance
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate

variable {M N R T : ℝ} {S : Finset ℤ} {g : ℤ → ℝ} {p P d D k u l : ℕ} {c : ℤ}

variable [NeZero d]


structure Data (d D p : ℕ) (c : ℤ) (T : ℝ) : Prop where
  scale : 1 ≤ T
  pos : 0 < D
  grid : 0 < p
  cop : c.natAbs.Coprime d
  log : 1 + Real.log p ≤ T
  tau : (d.divisors.card:ℝ) ≤ T
  freq : ∀ i < p, (i.divisors.card:ℝ) ≤ T

namespace Data
variable (h : Data d D p c T)
include h

omit [NeZero d] in
theorem tp : 0 < T := zero_lt_one.trans_le h.scale
theorem pp : 0 < d*D := mul_pos (NeZero.pos d) h.pos

theorem batch {U : Finset ℕ} {V : ℝ} (hv : 0 ≤ V)
    (hu : ∀ u ∈ U, D ∣ u)
    (hb : ∀ l ∈ range (d*D), ∑ u ∈ U, vertex S g (d*D) l u ≤ V) :
    ∑ u ∈ U, mode d S g c D u ≤ 2*T^3*d*((d*D:ℕ):ℝ)*V := by
  have ht := h.tp
  simp only [mode]
  rw [sum_comm]
  have hl (l : ℕ) (hl : l ∈ range (d*D)) :
      ∑ u ∈ U, vertex S g (d*D) l u*unitWave d D c l u ≤ V*(T^2*d*l.gcd d) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb l hl) (by positivity))
    rw [sum_mul]
    exact sum_le_sum fun u hi => mul_le_mul_of_nonneg_left
      (unitWave_bound h.pos h.cop h.tau (hu u hi) (Or.inl le_rfl)) vertex_pos
  refine (sum_le_sum hl).trans ?_
  rw [← mul_sum,← mul_sum]
  have he := gcd_range (NeZero.pos d) (Nat.le_mul_of_pos_right _ h.pos) h.tau h.scale
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ T^2*d)) hv).trans_eq ?_
  ring

theorem origin (b : Box M S) (g : ℤ → ℝ) :
    mode d S g c D 0 ≤ 2*T^3*d*((d*D:ℕ):ℝ)*(12*M)^2 := by
  simpa only [sum_singleton] using h.batch (U := {0}) (S := S) (g := g)
    (sq_nonneg (12*M)) (fun u hu => by rw [mem_singleton.mp hu]; exact dvd_zero D)
    (fun l _ => by rw [sum_singleton]; exact vertex_le b)

theorem by_grid (hg : Grid S p g) :
    ∑ u ∈ active D p, mode d S g c D u ≤
      2*T^3*d*((d*D:ℕ):ℝ)*((p:ℝ)*(equalPairs S g).card) := by
  refine h.batch (by positivity) (fun _ hu => (mem_active.mp hu).2.2) (fun l _ => ?_)
  exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => vertex_pos)) (vertex_grid hg _ _)

theorem by_modulus (b : Box M S) (hs : ((d*D:ℕ):ℝ) ≤ M) (g : ℤ → ℝ) :
    ∑ u ∈ active D p, mode d S g c D u ≤
      108*M^2*(T^2*d)*(T*((p:ℝ)/D)) := by
  have ht := h.tp
  have hy (u : ℕ) (hu : u ∈ active D p) :
      mode d S g c D u ≤ 108*M^2*(T^2*d)*((u/D).gcd d) := by
    rw [mul_assoc (108*M^2)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (vertex_mod b h.pp hs g u) (by positivity))
    rw [sum_mul]
    exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
      (unitWave_bound h.pos h.cop h.tau (mem_active.mp hu).2.2 (Or.inr le_rfl)) vertex_pos
  refine (sum_le_sum hy).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((gcd_active (NeZero.pos d) h.pos p).trans
    (mul_le_mul_of_nonneg_right h.tau (by positivity))) (by positivity)

end Data

end
end
end Collisions.Pairs
