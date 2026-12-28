module

public import MixedCube.ModeBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The full positive extension, with both pair estimates -/

namespace Collisions.Pairs
open Finset PrimeVariance
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate

variable {M N R T : ℝ} {S : Finset ℤ} {g : ℤ → ℝ} {p P d D k u l : ℕ} {c : ℤ}

variable [NeZero d]


def Alternative (M : ℝ) (S : Finset ℤ) (g : ℤ → ℝ) (d D : ℕ) (V : ℝ) :=
  ((equalPairs S g).card:ℝ) ≤ V ∨ (((d*D:ℕ):ℝ) ≤ M ∧ M^2/d ≤ V)

variable {V : ℝ}

omit [NeZero d] in
theorem Alternative.nonneg (h : Alternative M S g d D V) : 0 ≤ V :=
  h.elim (Nat.cast_nonneg _ |>.trans) fun he => (by positivity : 0 ≤ M^2/d).trans he.2

namespace Data
variable (h : Data d D p c T)
include h

theorem combined (b : Box M S) (hg : Grid S p g) (ha : Alternative M S g d D V) :
    ∑ u ∈ active D p, mode d S g c D u ≤
      108*T^3*d*((d*D:ℕ):ℝ)*(p*V) := by
  have ht := h.tp
  have hd := NeZero.pos d
  have hh : (1:ℝ) ≤ D := by exact_mod_cast h.pos
  rcases ha with he | ⟨hl,he⟩
  · exact (h.by_grid hg).trans (by gcongr; norm_num)
  · refine (h.by_modulus b hl g).trans ?_
    have hw : M^2 ≤ d*V := by rwa [div_le_iff₀ (by positivity),mul_comm] at he
    calc
      _ ≤ 108*(d*V)*(T^2*d)*(T*(p*D)) := by
        have h1 := div_le_self (Nat.cast_nonneg p) hh
        have h2 := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) p) hh
        have hv := (by positivity : 0 ≤ M^2/d).trans he
        gcongr
        exact h1.trans h2
      _ = _ := by push_cast; ring

theorem split_cost (K : ℕ) (S : Finset ℤ) (g : ℤ → ℝ) :
    (((d*D:ℕ):ℝ))*cost d S g c p D K ≤
      (D:ℝ)*(2*T)*K*mode d S g c D 0 +
      (D:ℝ)*(2*T)*T*∑ u ∈ active D p, mode d S g c D u := by
  have ht := h.tp
  have hc (u : ℕ) : coeff p u ≤ 2*T :=
    (coeff_le p u).trans (mul_le_mul_of_nonneg_left h.log (by norm_num))
  rw [cost_eq h.pos]
  let W (u : ℕ) := (D:ℝ)*coeff p u*multiplicity D K u*mode d S g c D u
  have he : ∑ u ∈ range p, W u = ∑ u ∈ insert 0 (active D p), W u := by
    refine (sum_subset ?_ ?_).symm
    · intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · exact mem_range.mpr h.grid
      · exact (mem_filter.mp hu).1
    · intro u hu hn
      have hh : ¬ D ∣ u := fun hdiv => hn (mem_insert.mpr (or_iff_not_imp_left.mpr
        fun h0 => mem_active.mpr ⟨mem_range.mp hu,h0,hdiv⟩))
      have hz : multiplicity D K u = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
        fun k hk => hh ((dvd_mul_right D k).trans (mem_filter.mp hk).2))
      simp [W,hz]
  refine he.trans_le ?_
  rw [sum_insert (by simp [mem_active]),mul_sum]
  unfold W
  rw [multiplicity_zero]
  refine add_le_add (mul_le_mul_of_nonneg_right (by gcongr; exact hc 0) mode_nonneg) ?_
  refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_right ?_ mode_nonneg
  have hm := (Nat.cast_le (α := ℝ) |>.mpr
    (multiplicity_le D K (mem_active.mp hu).2.1)).trans (h.freq u (mem_active.mp hu).1)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hc u) (by positivity)) hm
    (by positivity) (by positivity)

theorem cost_bound (b : Box M S) (hg : Grid S p g)
    (ha : Alternative M S g d D V) (K : ℕ) :
    cost d S g c p D K ≤ 600*T^5*((d:ℝ)*D)*((K:ℝ)*M^2+p*V) := by
  have ht := h.tp
  have hp := h.pos
  have hd := NeZero.pos d
  have hv := ha.nonneg
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((d*D:ℕ):ℝ) by positivity)
  refine (h.split_cost K S g).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (h.origin b g) (by positivity :
    0 ≤ (D:ℝ)*(2*T)*K)) (mul_le_mul_of_nonneg_left (h.combined b hg ha)
      (by positivity : 0 ≤ (D:ℝ)*(2*T)*T))).trans ?_
  have h1 := mul_le_mul_of_nonneg_right h.scale
    (by positivity : 0 ≤ T^4*(d:ℝ)^2*D^2*K*M^2)
  push_cast
  linarith only [h1,show 0 ≤ T^5*(d:ℝ)^2*D^2*K*M^2 by positivity,
    show 0 ≤ T^5*(d:ℝ)^2*D^2*p*V by positivity]

end Data

end
end
end Collisions.Pairs
