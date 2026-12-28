module

public import MixedCube.LinearTest
public import MixedCube.DifferenceMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Quadratic hits and short multiples of their differences -/

namespace Collisions.Recurrence
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

/-- D is the reciprocal of the minimum density. -/
structure Test (X T M D w α ν ζ : ℝ) (s : Finset ℤ) : Prop where
  budget : Budget X T
  upper : M ≤ X
  density : 1 ≤ D
  large : 10^16*T*D^2 ≤ M
  nonneg : 0 ≤ w
  narrow : 10^7*D^2*w ≤ 1
  loc : ∀ i ∈ s, |(i:ℝ)| ≤ 4*M
  count : M/D ≤ s.card
  near : ∀ i ∈ s, Near (α*(i:ℝ)^2 + ν*i + ζ) w

def threshold (M D : ℝ) := M/(100*D^2)
def shifts (M : ℝ) := (Plane.axis (8*M)).erase 0
def radius (M D : ℝ) := 10^7*D^2*M
def points (M D w α : ℝ) := (Plane.axis (radius M D)).filter fun i : ℤ =>
  i ≠ 0 ∧ Near (α*i) (48*w/threshold M D)

variable {M D X T w α ν ζ : ℝ} {s : Finset ℤ} {j r : ℤ}

namespace Test
variable (h : Test X T M D w α ν ζ s)
include h

theorem dp : 0 < D := zero_lt_one.trans_le h.density
theorem large' : 10^16*D^2 ≤ M := by
  linarith [h.large,mul_le_mul_of_nonneg_right h.budget.one (sq_nonneg D)]
theorem big : 10^16 ≤ M := by linarith [h.large',one_le_pow₀ (n := 2) h.density]
theorem one : 1 ≤ M := by linarith [h.big]
theorem mp : 0 < M := zero_lt_one.trans_le h.one
theorem size : 12 ≤ threshold M D := by
  have hd := h.dp
  rw [threshold,le_div_iff₀ (by positivity)]
  linarith [h.large',sq_nonneg D]
theorem kp : 0 < threshold M D := by linarith [h.size]
theorem radii : 1 ≤ radius M D ∧ radius M D ≤ X^20 := by
  have hm := h.mp
  have hx := h.budget.scale
  constructor
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h.density)) h.one
  · have he : 10^7*D^2 ≤ M := by linarith [h.large',sq_nonneg D]
    exact (mul_le_mul_of_nonneg_right he hm.le).trans ((by
      rw [← sq];exact pow_le_pow_left₀ hm.le h.upper 2 : M*M ≤ X^2).trans
      (pow_le_pow_right₀ hx (by decide)))

theorem in_shifts : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → i-k ∈ shifts M := by
  intro i hi k hk hn
  refine mem_erase.mpr ⟨sub_ne_zero.mpr hn,Plane.mem_axis.mpr ?_⟩
  rw [Int.cast_sub]
  exact (abs_sub ..).trans (by linarith [h.loc i hi,h.loc k hk])

theorem diff_hits {i : ℤ} (hi : i ∈ repeated s j) :
    Hits (2*M) (2*α*j) (α*(j:ℝ)^2+ν*j) (2*w) i := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hi
  refine ⟨(h.loc _ ha).trans_eq (by ring),?_⟩
  exact ((h.near _ hb).sub (h.near _ ha)).change (by push_cast;ring) (le_of_eq (by ring))

theorem approx (hj : threshold M D ≤ overlap s j) :
    ∃ r : ℤ, 0 < r ∧ (r:ℝ) ≤ 2048*M/overlap s j ∧
      Near (r*(2*α*j)) (48*w/overlap s j) := by
  have hd := h.dp
  have hw : 4096*(2*M)*(2*w) ≤ threshold M D := by
    rw [threshold,le_div_iff₀ (by positivity)]
    have hn := mul_le_mul_of_nonneg_left h.narrow h.mp.le
    linarith [h.mp]
  obtain ⟨r,hr,hb,he⟩ := linear_near (by linarith [h.one]) (h.size.trans hj)
    (hw.trans hj) (s := repeated s j) le_rfl (fun _ hi => h.diff_hits hi)
  exact ⟨r,hr,hb.trans_eq (by ring),he.mono (le_of_eq (by ring))⟩

end Test

end
end
end Collisions.Recurrence
