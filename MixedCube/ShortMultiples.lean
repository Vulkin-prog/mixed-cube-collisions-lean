module

public import MixedCube.QuadraticTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Retaining all multiplicities in the quadratic recurrence -/

namespace Collisions.Recurrence
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {M D X T w α ν ζ : ℝ} {s : Finset ℤ} {j r : ℤ}

namespace Test
variable (h : Test X T M D w α ν ζ s)
include h

theorem point (hj : j ∈ shifts M) (hc : threshold M D ≤ overlap s j) (hr : 0 < r)
    (hb : (r:ℝ) ≤ 2048*M/overlap s j) (he : Near (r*(2*α*j)) (48*w/overlap s j))
    {i : ℕ} (hi : 0 < i) (ht : (i:ℝ) ≤ overlap s j/threshold M D) :
    j*(2*r)*i ∈ multiples (points M D w α) j := by
  have hn := (mem_erase.mp hj).1
  have hu := Plane.mem_axis.mp (mem_erase.mp hj).2
  have hp := h.kp.trans_le hc
  have hm := h.mp
  have hd := h.dp
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hw := h.nonneg
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨Plane.mem_axis.mpr ?_,by
    exact mul_ne_zero (mul_ne_zero hn (by positivity)) (by positivity),?_⟩,
    dvd_mul_of_dvd_left (dvd_mul_right ..) _⟩
  · push_cast
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 2*(r:ℝ)),
      abs_of_nonneg (by positivity : 0 ≤ (i:ℝ))]
    refine (mul_le_mul (mul_le_mul hu (mul_le_mul_of_nonneg_left hb (by norm_num))
      (by positivity) (by positivity)) ht (by positivity) (by positivity)).trans ?_
    unfold threshold radius
    field_simp
    norm_num
  · refine (he.mul i).change (by push_cast;ring) ?_
    rw [Int.cast_natCast,abs_of_nonneg (by positivity : 0 ≤ (i:ℝ))]
    refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq ?_
    have hk := h.kp
    field_simp

theorem point_count (hj : j ∈ shifts M) (hc : threshold M D ≤ overlap s j)
    (k : ℕ) (hk : (k:ℝ) ≤ overlap s j/threshold M D) :
    k ≤ (multiples (points M D w α) j).card := by
  obtain ⟨r,hr,hb,he⟩ := h.approx hc
  have hn := (mem_erase.mp hj).1
  have hu : j*(2*r) ≠ 0 := mul_ne_zero hn (by positivity)
  have ht : (Ioc 0 k).card = k := by simp
  rw [← ht]
  apply card_le_card_of_injOn (fun i : ℕ => j*(2*r)*(i:ℤ))
  · intro i hi
    obtain ⟨hl,hh⟩ := mem_Ioc.mp hi
    exact h.point hj hc hr hb he hl ((Nat.cast_le.mpr hh).trans hk)
  · intro i _ l _ he
    exact Int.ofNat_inj.mp (mul_left_cancel₀ hu he)

theorem many : M/T ≤ (points M D w α).card := by
  have hd := h.dp
  have hm := h.mp
  have ht := h.budget.pos
  have hs : ((shifts M).card:ℝ) ≤ 3*(8*M) :=
    (Nat.cast_le.mpr (card_le_card (erase_subset ..))).trans (Plane.axis_size (by linarith [h.one]))
  have hp (i) (hi : i ∈ points M D w α) : i ≠ 0 ∧ |(i:ℝ)| ≤ X^20 :=
    ⟨(mem_filter.mp hi).2.1,(Plane.mem_axis.mp (mem_filter.mp hi).1).trans h.radii.2⟩
  have hh := charge h.in_shifts h.budget h.kp hp (fun _ hj => h.point_count hj)
  have hu := hh.trans (add_le_add_left (mul_le_mul_of_nonneg_right hs h.kp.le) _)
  have h2 : (2:ℝ) ≤ s.card := by
    refine le_trans ?_ h.count
    rw [le_div_iff₀ hd]
    linarith [h.large',le_self_pow₀ h.density (by decide : (2:ℕ) ≠ 0)]
  have he : (M/D)^2/2 ≤ (s.card:ℝ)^2-s.card := by
    nlinarith [pow_le_pow_left₀ (by positivity) h.count 2]
  have hv := he.trans hu
  rw [div_le_iff₀ ht]
  unfold threshold at hv
  field_simp at hv
  linarith

end Test

end
end
end Collisions.Recurrence
