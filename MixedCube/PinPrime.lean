module

public import MixedCube.ColumnRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Pinning a prime without making a direction primitive -/

namespace Collisions.Column
open Finset Real Filter Complements Plane Rows Amplification
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology

variable {ι κ μ : Type*} {S : Finset ι} {f : ι → κ} {g : ι → μ}
  {a b c d p q r s t u v w i j k l m n x y z : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ : ℝ} {e h o : ℕ}

variable {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
    {s₁ s₂ t₁ t₂ u₁ u₂ n₁ n₂ : ℤ}

theorem prime_test (hp : Prime v₁.p) (hr : ¬ v₁.p ∣ v₁.r)
    (ht : v₁.p ∣ Z.1+(v₁.k-v₁.j)*t)
    (hd : v₁.p ∣ dot (v₁.row v₂) Z) (ha : parallel A (v₁.row v₂)) :
    v₁.p ∣ Z.1 * dot A Z := by
  by_cases hx : v₁.p ∣ dot A Z
  · exact dvd_mul_of_dvd_right hx _
  have he : (v₁.row v₂).2 * dot A Z = A.2 * dot (v₁.row v₂) Z := by
    simp only [dot,parallel,det] at ha ⊢
    linear_combination Z.1*ha
  have hh : v₁.p ∣ (v₁.row v₂).2 * dot A Z := he.symm ▸ dvd_mul_of_dvd_right hd _
  have hn : v₁.p ∣ v₁.r*(v₁.j-v₁.k) := (hp.dvd_or_dvd hh).resolve_right hx
  have h₁ : v₁.p ∣ (v₁.k-v₁.j)*t :=
    dvd_mul_of_dvd_left (dvd_sub_comm.mp ((hp.dvd_or_dvd hn).resolve_left hr)) _
  exact dvd_mul_of_dvd_left ((dvd_add_left h₁).mp ht) _

theorem parallel_chain (hn : A ≠ 0) (h : parallel A B) (h' : parallel A C) :
    parallel B C := by
  have he : A.1 ≠ 0 ∨ A.2 ≠ 0 :=
    or_iff_not_imp_left.mpr fun hx hy => hn (Prod.ext (not_ne_iff.mp hx) hy)
  simp only [parallel,det] at h h' ⊢
  rcases he with he|he
  · apply mul_left_cancel₀ he
    linear_combination B.1*h'-C.1*h
  · apply mul_left_cancel₀ he
    linear_combination B.2*h'-C.2*h

theorem row_unique {v w : Arm} (h : parallel (v₁.row v₂) (v.row w))
    (hr : v.r = v₁.r) (hs : w.r = v₂.r) (hj : v.j = v₁.j) (hj' : w.j = v₂.j)
    (hn : v₁.r ≠ 0) (hm : v₁.j*v₂.r-v₂.j*v₁.r ≠ 0) : v.k = v₁.k := by
  simp only [parallel,det,Arm.row,hr,hs,hj,hj'] at h
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (v.k-v₁.k)*(v₁.r*(v₁.j*v₂.r-v₂.j*v₁.r)) = 0 by
    linear_combination -h)).resolve_right (mul_ne_zero hn hm)

end
end
end Collisions.Column
