module

public import MixedCube.CommonTick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Spacing from the prescribed quadratic fibre on an opening pair -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {M N R T b Δ : ℝ} {S : Finset ℤ}
  {E A : Finset Edge} {r s t l m a c : ℤ} {q d : ℕ} {e k : Edge} {f g : ℤ → ℝ}
variable {y : ℤ → ℝ}

namespace Bundle
variable (h : Bundle M N R T b Δ t y S q a)
include h

theorem tau : (q.divisors.card:ℝ) ≤ T := by
  have hn : (q:ℝ) ≤ N := h.approx.size.trans (by
    simpa using h.scale.nB (by norm_num : (1:ℝ) ≤ 10^24)
      (by decide : 4 < 2048) (by decide : 6 ≤ 10))
  exact h.scale.budget.tau _ (hn.trans ((le_mul_of_one_le_left h.scale.np.le
    h.scale.m1).trans (le_self_pow₀ h.scale.budget.scale (by decide))))

theorem spread {U : Finset ℤ} (hu : U ⊆ S) (hc : 2*T ≤ U.card) :
    ∃ i ∈ U, ∃ j ∈ U, U.card*Real.sqrt q ≤ 4*T*((i:ℝ)-j) := by
  have ht := h.scale.tp
  have hp := Real.sqrt_pos.mpr h.qp
  have hn : (0:ℝ) < U.card := by linarith
  by_contra! hf
  let L : ℝ := U.card*Real.sqrt q/(4*T)
  have hl : 0 ≤ L := by unfold L;positivity
  have hr : ((U.image (residue (Fibre.step q))).card:ℝ) ≤ T :=
    (Nat.cast_le.mpr (Fibre.root_classes h.approx.pos h.approx.cop
      (fun _ hi => h.quadratic_congr (hu hi)))).trans h.tau
  have hh (c : ℤ) (_ : c ∈ U.image (residue (Fibre.step q))) :
      ((U.filter fun i => residue (Fibre.step q) i = c).card:ℝ) ≤ 1+L/Real.sqrt q := by
    refine packing (fun x : ℤ => (x:ℝ)) hp hl ?_ ?_
    · intro i hi j hj
      unfold L
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact (hf i (mem_filter.mp hi).1 j (mem_filter.mp hj).1).le
    · intro i hi j hj hn'
      have he := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      exact (Fibre.step_ge h.approx.pos).trans (Fibre.int_gap hn' (residue_dvd he))
  have he := (by_image _ hh).trans (mul_le_mul_of_nonneg_right hr (by positivity))
  rw [show L/Real.sqrt q = U.card/(4*T) by unfold L;field_simp,mul_add,mul_one,
    show T*(U.card/(4*T)) = U.card/4 by field_simp] at he
  linarith

theorem quota_big : 2*T ≤ quota M R T := by
  have hr := h.scale.rp
  have ht := h.scale.tp
  rw [quota,le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring)) (h.scale.mB (by norm_num : (2:ℝ) ≤ 10^24)
    (by decide : 2 < 2048) (by decide : 2 ≤ 4))

theorem row_bound : S.card*Real.sqrt q ≤ 4*T*M := by
  obtain ⟨i,hi,j,hj,hg⟩ := h.spread (Subset.refl S) (h.quota_big.trans h.mass)
  have ht := h.scale.tp
  exact hg.trans (mul_le_mul_of_nonneg_left (by linarith [h.loc i hi,h.loc j hj]) (by positivity))

theorem root : Real.sqrt q ≤ 4*T^2*R^2 := by
  have ht := h.scale.tp
  have hr := h.scale.rp
  have hm := h.scale.mp
  have hh := (mul_le_mul_of_nonneg_right h.mass (Real.sqrt_nonneg q)).trans h.row_bound
  unfold quota at hh
  field_simp at hh
  linarith

theorem grid_bound : (grid t q:ℝ) ≤ T^6*R^5 := by
  have ht := h.scale.tp
  have hr := h.scale.rp
  have he := pow_le_pow_left₀ (Real.sqrt_nonneg _) h.root 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at he
  rw [grid_cast h.pos]
  refine (mul_le_mul h.small he h.qp.le (by positivity)).trans ?_
  field_simp
  linarith [h.scale.big,le_self_pow₀ h.scale.one (by decide : (2:ℕ) ≠ 0)]

end Bundle

end
end
end Collisions.Graph
