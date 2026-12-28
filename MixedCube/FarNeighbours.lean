module

public import MixedCube.Consecutive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Finding many third neighbours beyond a multiple of the first gap -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {S : Finset ℤ} {r : ℤ} {M R T W : ℝ}

def weight (S : Finset ℤ) (r : ℤ) :=
  ∑ y ∈ S with r < y, (gap S r:ℝ)/((y:ℝ)-r)

theorem term_nonneg {y : ℤ} (h : r < y) : 0 ≤ (gap S r:ℝ)/((y:ℝ)-r) :=
  div_nonneg (by exact_mod_cast nonneg_gap S r) (sub_nonneg.mpr (by exact_mod_cast h.le))

theorem weight_nonneg (S : Finset ℤ) (r : ℤ) : 0 ≤ weight S r :=
  sum_nonneg fun _ hy => term_nonneg (mem_filter.mp hy).2

theorem heavy_bound (hm : 1 ≤ M) (ht : 0 < T) (hu : 1+Real.log (8*M) ≤ T)
    (hl : ∀ i ∈ S, |(i:ℝ)| ≤ 4*M) :
    ((S.filter fun r => 100*T < weight S r).card:ℝ) ≤ S.card/100 := by
  have hh := weighted_filter S (fun r => 100*T < weight S r) (weight S)
    (fun i _ => weight_nonneg S i) (fun _ _ h => h.le)
  unfold weight at hh
  simp_rw [sum_filter] at hh
  rw [sum_comm] at hh
  simp_rw [← sum_filter] at hh
  have he := hh.trans (sum_le_sum (fun y hy => (to_fixed hy hm hl).trans hu))
  rw [sum_const,nsmul_eq_mul] at he
  unfold weight
  apply le_of_mul_le_mul_right _ ht
  linarith

def far (S : Finset ℤ) (r : ℤ) (R W T : ℝ) :=
  (ahead S r W).filter fun y : ℤ => (gap S r:ℝ)*W ≤ T^2*R*((y:ℝ)-r)

theorem near_count (hr : 0 < R) (hw : 0 < W) (ht : 10^6 ≤ T)
    (hh : weight S r ≤ 100*T) :
    (((ahead S r W).filter fun y : ℤ =>
      T^2*R*((y:ℝ)-r) < (gap S r:ℝ)*W).card:ℝ) ≤ W/(4000*R) := by
  have hp : 0 < T := by linarith
  have hs := weighted_filter (ahead S r W)
    (fun y : ℤ => T^2*R*((y:ℝ)-r) < (gap S r:ℝ)*W)
    (fun y => (gap S r:ℝ)/((y:ℝ)-r)) (W := T^2*R/W)
    (fun _ hy => term_nonneg (mem_ahead.mp hy).2.1) (by
      intro y hy hb
      exact (div_le_div_iff₀ hw (sub_pos.mpr (by exact_mod_cast
        (mem_ahead.mp hy).2.1))).mpr hb.le)
  have he : ahead S r W ⊆ S.filter (r < ·) := fun _ hy =>
    mem_filter.mpr ⟨(mem_ahead.mp hy).1,(mem_ahead.mp hy).2.1⟩
  have hl := hs.trans ((sum_le_sum_of_subset_of_nonneg he
    (fun _ hy _ => term_nonneg (mem_filter.mp hy).2)).trans hh)
  refine (le_div_iff₀ (by positivity)).mpr ?_
  have h1 := (le_div_iff₀ (by positivity : 0 < T^2*R/W)).mpr hl
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
  field_simp
  linarith

theorem far_count (h : Rich M R S r) (hr : 0 < R)
    (hw : 100000*R ≤ W) (hm : W ≤ M) (ht : 10^6 ≤ T) (hh : weight S r ≤ 100*T) :
    W/(4000*R) ≤ (far S r R W T).card := by
  have hn := near_count hr (by linarith : 0 < W) ht hh
  have hc := count_rest (s := ahead S r W) (a := far S r R W T)
    (b := (ahead S r W).filter fun y : ℤ => T^2*R*((y:ℝ)-r) < (gap S r:ℝ)*W)
    (by
      intro y hy
      rcases le_or_gt ((gap S r:ℝ)*W) (T^2*R*((y:ℝ)-r)) with he|he
      · exact Or.inl (mem_filter.mpr ⟨hy,he⟩)
      · exact Or.inr (mem_filter.mpr ⟨hy,he⟩))
  linarith [h W hw hm,show W/(2000*R) = 2*(W/(4000*R)) by ring]

end
end
end Collisions.Graph
