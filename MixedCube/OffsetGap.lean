module

public import MixedCube.ContentSeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Spacing along the offset line -/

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

theorem offset_gap (hr : 0 < R) (ha : Dyadic R A) (he : Columns.content A = h)
    (hh : 0 < h) (hb : det B A = z) (hc : det C A = z) (hne : B ≠ C) :
    R/h ≤ |(B.1:ℝ)-C.1| := by
  have hn := ha.first_ne hr
  have hd : B.1 ≠ C.1 := by
    intro ht
    apply hne
    refine Prod.ext ht (mul_right_cancel₀ hn ?_)
    unfold det at hb hc
    rw [ht] at hb
    linarith
  have hl : A.1 ∣ (h:ℤ)*(B.1-C.1) := by
    refine line_dvd (B := ((h:ℤ)*(B.1-C.1),(h:ℤ)*(B.2-C.2))) hn ?_
      (he.symm ▸ dvd_mul_right ..) (he.symm ▸ dvd_mul_right ..)
    simp only [det] at hb hc ⊢
    linear_combination -(h:ℤ)*hb + (h:ℤ)*hc
  have hv := Int.natAbs_le_of_dvd_ne_zero hl
    (mul_ne_zero (show (h:ℤ) ≠ 0 by positivity) (sub_ne_zero.mpr hd))
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact ha.1.trans (by simpa [abs_mul] using Nat.cast_le (α := ℝ) |>.mpr hv)

theorem offset_count (hr : 0 < R) (ha : Dyadic R A) (he : Columns.content A = h)
    (hh : 0 < h) (hk : 1 ≤ K) (hj : 0 ≤ J)
    (hp : ∀ B ∈ P, det B A = z ∧ |(B.1:ℝ)| ≤ K*(R+J)) :
    (P.card:ℝ) ≤ 3*K*h*(1+J/R) := by
  have hk' : 0 < K := by linarith
  refine le_trans (packing (fun B : Point => (B.1:ℝ)) (by positivity : 0 < R/h)
    (by positivity : 0 ≤ 2*(K*(R+J))) ?_
    (fun B hb C hc => offset_gap hr ha he hh (hp B hb).1 (hp C hc).1)) ?_
  · intro B hb C hc
    linarith [(abs_le.mp (hp B hb).2).2,(abs_le.mp (hp C hc).2).1]
  · have hm : 1 ≤ K*(h:ℝ) := one_le_mul_of_one_le_of_one_le hk (by exact_mod_cast hh)
    rw [div_div_eq_mul_div]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hm hr.le, show 0 ≤ K*h*J by positivity]

end
end
end Collisions.Column
