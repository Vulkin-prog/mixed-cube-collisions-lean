module

public import MixedCube.RowSpread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A popular displacement at a scale chosen after the rational line -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {M N R T b Δ : ℝ} {S : Finset ℤ}
  {E A : Finset Edge} {r s t l m a c : ℤ} {q d : ℕ} {e k : Edge} {f g : ℤ → ℝ}

def lengths (V : ℝ) := Ioc 0 ⌊V⌋

theorem mem_lengths {V : ℝ} : l ∈ lengths V ↔ 0 < l ∧ (l:ℝ) ≤ V := by
  rw [lengths,mem_Ioc,Int.le_floor]

theorem shifts_count (hi : m ∈ row M R T E k) {V : ℝ}
    (hv : 100000*R ≤ V) (hu : V ≤ M) :
    V/(2000*R) ≤ ((lengths V).filter fun l => extra E k m l).card := by
  obtain ⟨_,hr,_⟩ := mem_filter.mp (chosen_useful (row_mem hi))
  refine (hr V hv hu).trans (Nat.cast_le.mpr ?_)
  refine card_le_card_of_injOn (fun y : ℤ => y-k.1) ?_ (fun _ _ _ _ he => sub_left_inj.mp he)
  intro y hy
  obtain ⟨he,hp,hh⟩ := mem_ahead.mp hy
  refine mem_filter.mpr ⟨mem_lengths.mpr ⟨sub_pos.mpr hp,by rwa [Int.cast_sub]⟩,?_⟩
  simpa only [extra,add_sub_cancel] using mem_column.mp he

theorem popular_length (h : Scale M N R T) (hc : quota M R T ≤ (row M R T E k).card)
    {V : ℝ} (hv : 100000*R ≤ V) (hu : V ≤ M) :
    ∃ l ∈ lengths V, width M R T*V ≤
      (l:ℝ)*(common E (chosen M R T E) k l).card := by
  have hr := h.rp
  have ht := h.tp
  have hm := h.mp
  have hp : 0 < V := by linarith
  have hv' : 1 ≤ V := by linarith [h.density]
  have hh := sum_le_sum (s := row M R T E k) fun i hi => shifts_count hi hv hu
  rw [sum_const,nsmul_eq_mul,count_swap] at hh
  have hg := harmonic_int hv' (S := lengths V) (fun _ hl => mem_lengths.mp hl)
  have he := hg.trans ((add_le_add le_rfl (Real.log_le_log hp hu)).trans h.logM)
  by_contra! hf
  have hw := h.wp
  have hu' (l) (hl : l ∈ lengths V) :
      ((common E (chosen M R T E) k l).card:ℝ) ≤ width M R T*V*(l:ℝ)⁻¹ := by
    have hl' : 0 < (l:ℝ) := by exact_mod_cast (mem_lengths.mp hl).1
    rw [← div_eq_mul_inv,le_div_iff₀ hl',mul_comm]
    exact (hf l hl).le
  have hh' := (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ V/(2000*R))).trans
    (hh.trans (sum_le_sum hu'))
  rw [← mul_sum] at hh'
  have ht' := hh'.trans (mul_le_mul_of_nonneg_left he (by positivity))
  unfold width quota at ht'
  field_simp at ht'
  linarith [h.big]

def reach (M R T G : ℝ) := M/(1+T^5*R^3*G)

theorem reach_spec (h : Scale M N R T) {G : ℝ} (hg : 0 ≤ G) (hg' : G ≤ 1) :
    100000*R ≤ reach M R T G ∧ reach M R T G ≤ M ∧
    G*reach M R T G/M ≤ 1/(T^5*R^3) := by
  have hr := h.rp
  have ht := h.tp
  have hm := h.mp
  unfold reach
  refine ⟨?_,div_le_self hm.le (le_add_of_nonneg_right (by positivity)),?_⟩
  · rw [le_div_iff₀ (by positivity)]
    have he := h.mB (by norm_num : (200000:ℝ) ≤ 10^24)
      (by decide : 5 < 2048) (by decide : 4 ≤ 4)
    have hl := h.mB (by norm_num : (200000:ℝ) ≤ 10^24)
      (by decide : 0 < 2048) (by decide : 1 ≤ 4)
    linarith [mul_le_mul_of_nonneg_left hg' (show 0 ≤ T^5*R^4 by positivity)]
  · field_simp
    linarith

end
end
end Collisions.Graph
