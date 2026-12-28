module

public import MixedCube.ContentLines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A determinant divisible by the product of the content and the modulus -/

namespace Collisions.Column
open Finset Real Filter Complements Plane Rows Amplification Plane.Columns
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology

variable {ι κ μ : Type*} {S : Finset ι} {f : ι → κ} {g : ι → μ}
  {a b c d p q r s t u v w i j k l m n x y z : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ : ℝ} {e o : ℕ}

variable {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
    {s₁ s₂ t₁ t₂ u₁ u₂ n₁ n₂ : ℤ}

variable {A₁ A₂ Z₁ Z₂ : Point} {h h₁ h₂ : ℕ} {P : Finset Point}

theorem congruent_det (hv : Visible X d)
    (ha : Columns.content A = h) (hb : Columns.content B = h)
    (hl : d ∣ c*det A X) (hr : d ∣ c*det B X) : (h:ℤ)*d ∣ c*det A B := by
  obtain ⟨ha₁,ha₂⟩ := divides_iff.mp (dvd_of_eq ha.symm)
  obtain ⟨hb₁,hb₂⟩ := divides_iff.mp (dvd_of_eq hb.symm)
  refine visible_cancel hv ?_ ?_ (dvd_mul_of_dvd_right
    (dvd_sub (dvd_mul_of_dvd_left ha₁ _) (dvd_mul_of_dvd_left ha₂ _)) _)
  · convert dvd_sub (mul_dvd_mul hb₁ hl) (mul_dvd_mul ha₁ hr) using 1
    unfold det
    ring
  · convert dvd_sub (mul_dvd_mul hb₂ hl) (mul_dvd_mul ha₂ hr) using 1
    unfold det
    ring

def grade (A : Point) := (A.2:ℝ)/A.1

def Dyadic (R : ℝ) (A : Point) :=
  R ≤ |(A.1:ℝ)| ∧ |(A.1:ℝ)| ≤ 2*R ∧ |(A.2:ℝ)| ≤ 2*R

theorem Dyadic.first_ne (ha : Dyadic R A) (hr : 0 < R) : A.1 ≠ 0 := by
  intro hh
  have he := ha.1
  simp [hh] at he
  linarith

theorem Dyadic.grade_le (ha : Dyadic R A) (hr : 0 < R) : |grade A| ≤ 2 := by
  rw [grade,abs_div,div_le_iff₀ (hr.trans_le ha.1)]
  linarith [ha.1,ha.2.2]

theorem grade_det (ha : A.1 ≠ 0) (hb : B.1 ≠ 0) :
    |((det A B:ℤ):ℝ)| = |(A.1:ℝ)| *  |(B.1:ℝ)| * |grade A-grade B| := by
  rw [abs_sub_comm (grade A),← abs_mul,← abs_mul]
  apply congrArg abs
  unfold det grade
  push_cast
  field_simp

theorem grade_gap (hr : 0 < R) (hc : 0 < c) (ha : Dyadic R A) (hb : Dyadic R B)
    (hn : det A B ≠ 0) (he : (h:ℤ)*d ∣ c*det A B) :
    (h:ℝ)* |(d:ℝ)| / (4*c*R^2) ≤ |grade A-grade B| := by
  have hi := Int.natAbs_le_of_dvd_ne_zero he (mul_ne_zero hc.ne' hn)
  have ht : (h:ℝ)* |(d:ℝ)| ≤ c*|((det A B:ℤ):ℝ)| := by
    have hh := Nat.cast_le (α := ℝ) |>.mpr hi
    simpa [abs_mul,abs_of_pos (show (0:ℝ) < c by exact_mod_cast hc)] using hh
  rw [grade_det (ha.first_ne hr) (hb.first_ne hr)] at ht
  rw [div_le_iff₀ (by positivity)]
  have hs := mul_le_mul ha.2.1 hb.2.1 (abs_nonneg _) (by positivity)
  have hw : (0:ℝ) ≤ c*|grade A-grade B| := by positivity
  nlinarith only [ht,mul_le_mul_of_nonneg_right hs hw]

end
end
end Collisions.Column
