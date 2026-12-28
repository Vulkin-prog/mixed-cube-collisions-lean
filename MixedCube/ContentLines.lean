module

public import MixedCube.FixedRows
public import KloostermanComplements.ContentSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Integer lines of fixed content and their first coordinates -/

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

theorem line_dvd (hn : A.1 ≠ 0) (he : det A B = 0)
    (hx : (Columns.content A:ℤ) ∣ B.1) (hy : (Columns.content A:ℤ) ∣ B.2) : A.1 ∣ B.1 := by
  let a := A.1.gcdA A.2
  let b := A.1.gcdB A.2
  have hc : (Columns.content A:ℤ) ≠ 0 := by
    exact_mod_cast (Int.gcd_pos_of_ne_zero_left A.2 hn).ne'
  obtain ⟨z,hz⟩ := dvd_add (dvd_mul_of_dvd_left hx a) (dvd_mul_of_dvd_left hy b)
  refine ⟨z,mul_left_cancel₀ hc ?_⟩
  rw [mul_left_comm _ A.1,← hz,Columns.content,Int.gcd_eq_gcd_ab]
  unfold a b
  unfold det at he
  linear_combination -A.1.gcdB A.2 * he

theorem content_unique (ha : A.1 ≠ 0) (hb : B.1 ≠ 0) (hh : Columns.content A = Columns.content B)
    (he : det A B = 0) (hs : 0 < A.1 ↔ 0 < B.1) : A = B := by
  have h₁ := line_dvd ha he (hh ▸ Int.gcd_dvd_left _ _) (hh ▸ Int.gcd_dvd_right _ _)
  have he' : det B A = 0 := by rw [det_swap,he,neg_zero]
  have h₂ := line_dvd hb he' (hh.symm ▸ Int.gcd_dvd_left _ _) (hh.symm ▸ Int.gcd_dvd_right _ _)
  have h₃ := Int.natAbs_le_of_dvd_ne_zero h₁ hb
  have h₄ := Int.natAbs_le_of_dvd_ne_zero h₂ ha
  have hi : A.1 = B.1 := by omega
  apply Prod.ext hi
  apply mul_left_cancel₀ ha
  rw [det,← hi,mul_comm A.2] at he
  exact (sub_eq_zero.mp he).symm

def Visible (X : Point) (d : ℤ) := ∃ i j k : ℤ, X.1*i + X.2*j + d*k = 1

theorem visible_cancel (hv : Visible X d)
    (hl : (h:ℤ)*d ∣ z*X.1) (hr : (h:ℤ)*d ∣ z*X.2) (hd : (h:ℤ) ∣ z) :
    (h:ℤ)*d ∣ z := by
  obtain ⟨i,j,k,he⟩ := hv
  have hx := dvd_add (dvd_mul_of_dvd_left hl i) (dvd_mul_of_dvd_left hr j)
  have ht := dvd_add hx (dvd_mul_of_dvd_left (mul_dvd_mul hd (dvd_refl d)) k)
  exact (by convert ht using 1;linear_combination -z*he)

end
end
end Collisions.Column
