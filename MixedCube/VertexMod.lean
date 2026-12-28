module

public import MixedCube.GridParseval
public import MixedCube.PhaseTest
public import MixedCube.BranchBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The two orders of Parseval summation on the right vertex set -/

namespace Collisions.Pairs
open Finset PrimeVariance
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate

variable {M N R T : ℝ} {S : Finset ℤ} {g : ℤ → ℝ} {p P d D k u l : ℕ} {c : ℤ}


structure Box (M : ℝ) (S : Finset ℤ) : Prop where
  scale : 1 ≤ M
  loc : ∀ s ∈ S, |(s:ℝ)| ≤ 4*M

theorem Box.pos (b : Box M S) : 0 < M := zero_lt_one.trans_le b.scale

theorem Box.card (b : Box M S) : (S.card:ℝ) ≤ 12*M :=
  (Nat.cast_le.mpr (card_le_card (show S ⊆ Complements.Plane.axis (4*M) from
    fun _ hi => Complements.Plane.mem_axis.mpr (b.loc _ hi)))).trans
      (Graph.Geometry.axis_bound b.scale)

theorem Box.distance (b : Box M S) {s t : ℤ} (hs : s ∈ S) (ht : t ∈ S) :
    |(s:ℝ)-t| ≤ 8*M :=
  (abs_sub ..).trans ((add_le_add (b.loc _ hs) (b.loc _ ht)).trans_eq (by ring))

theorem vertex_pos : 0 ≤ vertex S g P l u := wave_pos ..

theorem vertex_le (b : Box M S) : vertex S g P l u ≤ (12*M)^2 :=
  (wave_le ..).trans (pow_le_pow_left₀ (by positivity) b.card _)

theorem residues_bound (b : Box M S) (hp : 0 < P) (hs : (P:ℝ) ≤ M) :
    (P:ℝ)*(equalPairs S (fun s => -(s:ℝ)/P)).card ≤ 108*M^2 := by
  have hh : (0:ℝ) < P := by exact_mod_cast hp
  have he (s t : ℤ) (ht : Same (-(s:ℝ)/P) (-(t:ℝ)/P)) : (P:ℤ) ∣ t-s := by
    refine (int_iff hp _).mp ?_
    unfold Same at ht
    rwa [← sub_div,neg_sub_neg,← Int.cast_sub] at ht
  have hh' (s : ℤ) (_hs : s ∈ S) :
      ∑ t ∈ S, (if Same (-(s:ℝ)/P) (-(t:ℝ)/P) then (1:ℝ) else 0) ≤ 1+8*M/P := by
    rw [sum_boole]
    refine packing (fun x : ℤ => (x:ℝ)) hh (by have := b.pos; positivity) ?_ ?_
    · intro i hi j hj
      exact (le_abs_self _).trans (b.distance (mem_filter.mp hi).1 (mem_filter.mp hj).1)
    · intro i hi j hj hn
      refine Fibre.int_gap hn ?_
      simpa only [sub_sub_sub_cancel_right] using
        dvd_sub (he s i (mem_filter.mp hi).2) (he s j (mem_filter.mp hj).2)
  rw [equalPairs,count_filter,sum_product]
  have h := sum_le_sum hh'
  rw [sum_const,nsmul_eq_mul] at h
  have hm := b.pos
  refine (mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_right b.card (by positivity))) hh.le).trans ?_
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hs hm.le]

theorem vertex_mod (b : Box M S) (hp : 0 < P) (hs : (P:ℝ) ≤ M) (g : ℤ → ℝ) (u : ℕ) :
    ∑ l ∈ range P, vertex S g P l u ≤ 108*M^2 := by
  have h : Grid S P (fun s => -(s:ℝ)/P) := by
    intro s _
    refine ⟨-s,?_⟩
    push_cast; field_simp
  have he (l : ℕ) (s : ℤ) :
      (u:ℝ)*g s - (l:ℝ)*s/P = l*(-(s:ℝ)/P) + (u:ℝ)*g s := by ring
  simp_rw [vertex,he]
  exact (parseval_grid h _).trans (residues_bound b hp hs)

end
end
end Collisions.Pairs
