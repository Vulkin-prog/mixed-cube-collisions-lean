module

public import MixedCube.BadShort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # All small-gcd projection remainders together -/

namespace Collisions.Marked
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto ray ch l2)
open FreeNumerator.Conduct (pool mem_pool zeta chiDelta lifted)
open DirichletCharacter
open Complements.Central (tau Point Cover same target target_coe target_unit inside in_box below_power)
open Collisions.Progressions (Ambient Between Near Inner Small)
variable {ι κ μ : Type*} {p q c d j k l r i w z f m n g b u v t e L₀ D₀ q₁ q₂ r₁ r₂ n₁ n₂ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ ν ω σ x y ζ t₁ t₂ : ℝ} {a s s' : ℤ}
    {F G : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {E : Finset ι} {f₁ f₂ : ι → ℂ}


open Collisions.Progressions (rawTest Test test test_apply onSet onSet_apply span count_class)
open Collisions.Progressions (weighted weighted_apply)
open Complements.Central (divisor_totient tau_one)
variable {P P' : Test}
open FreeNumerator (mem_box card_box)
variable {s₀ t₀ : ℕ × ℕ} {w₀ w₁ : Quad} {S₀ T₀ : Finset Quad}
    {E₀ : Finset (ℕ × ℕ)} {b₀ : ι → ℕ} {c₀ : Quad → ℂ}
open Progressions (Thin large_squares)

variable (h : Dyad a I Q N W Z)
include h

theorem Dyad.cost (hq : q ∈ I) : tau q^4 * W / q ≤ Z^4*W/Q := by
  have hw := h.wp
  have hz := h.zp
  have hp := h.qp
  have ht : 0 ≤ tau q := Nat.cast_nonneg _
  gcongr
  · exact h.tq _ hq
  · exact (h.ql hq).le

theorem Dyad.rem_one (ht : Z^4*W ≤ Q) (hP : ∀ q [NeZero q], Budget q (centre P q) 1)
    (hz : w₀ ∈ onGrid I N W) :
    ‖P (del a W w₀) - core P a w₀‖ ≤ 3 * (Z^4*W/Q) := by
  obtain ⟨hi,hg⟩ := mem_filter.mp hz
  obtain ⟨⟨hq,hd⟩,_⟩ := mem_grid.mp hi
  have h₁ := h.pos hq
  have h₂ := h.pos hd
  have : NeZero w₀.1.1 := ⟨h₁.ne'⟩
  have : NeZero w₀.1.2 := ⟨h₂.ne'⟩
  have hb := (h.cost hq).trans ((div_le_one h.qp).mpr ht)
  refine (pair_remainder (u:=w₀.2.1) (v:=w₀.2.2) (hP _) (h.cp' hq) (h.cp' hd) hg).trans ?_
  have hw := h.wp
  have hc : 0 ≤ tau w₀.1.2 := Nat.cast_nonneg _
  rw [mul_div_right_comm (tau w₀.1.2^4 * W)]
  have he := (mul_le_of_le_one_right (show 0 ≤ tau w₀.1.2^4 * W / w₀.1.2
    by positivity) hb).trans (h.cost hd)
  linarith only [h.cost hq,h.cost hd,he]

theorem Dyad.grid_card : ((grid I N).card:ℝ) ≤ (2*Q)^2 * (2*N)^2 := by
  have hp := h.qp
  have hn := h.np
  simp only [grid,card_product,Nat.cast_mul,sq]
  gcongr <;> first | exact h.card | exact card_box hn.le

theorem Dyad.rem_all (ht : Z^4*W ≤ Q) (hP : ∀ q [NeZero q], Budget q (centre P q) 1) :
    ∑ z ∈ onGrid I N W, ‖P (del a W z) - core P a z‖ ≤ 48 * Z^4 * W * Q * N^2 := by
  refine (sum_le_sum (fun z hz => h.rem_one ht hP hz)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hi : ((onGrid I N W).card:ℝ) ≤ (2*Q)^2 * (2*N)^2 :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans h.grid_card
  have hw := h.wp
  have hp := h.qp
  exact (mul_le_mul_of_nonneg_right hi (by positivity)).trans_eq (by field_simp;ring)

end
end
end Collisions.Marked
