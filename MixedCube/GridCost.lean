module

public import MixedCube.ChoiceRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Dyadic pair count weighted by the common divisor -/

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

variable {I₁ I₂ I₃ I₄ : Finset Pattern}

theorem ways_step (f : ι → ℤ) (hh : 0 < h) (hr : (h:ℝ) ≤ 2*R)
    (hf : ∀ i ∈ S, |(f i:ℝ)| ≤ 2*R ∧ (h:ℤ) ∣ f i) :
    Ways S f (6*R/h) := by
  have hh' : 0 < (h:ℝ) := by positivity
  have hu : 0 < R := by linarith
  have he (x : ℤ) (hm : x ∈ S.image f) : |(x:ℝ)| ≤ 2*R ∧ (h:ℤ) ∣ x := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    exact hf i hi
  refine le_trans (packing (fun x : ℤ => (x:ℝ)) hh' (by positivity : 0 ≤ 4*R) ?_
    (fun x hx y hy hn => Fibre.int_gap hn (dvd_sub (he x hx).2 (he y hy).2))) ?_
  · intro x hx y hy
    linarith [(abs_le.mp (he x hx).1).2,(abs_le.mp (he y hy).1).1]
  · field_simp
    linarith

theorem grid_cost (hs : Scales K G L R J) (hi : ∀ i ∈ I, Boxed K G L R J d i)
    (hj : π₁ ∈ I) (hc : ∀ i ∈ I, i.common = π₁.common) :
    Ways I Pattern.ratios (36*R^2/π₁.common) := by
  have hm := (hi _ hj).pos hs
  have hd (i) (h : i ∈ I) := divides_iff.mp
    (show π₁.common ∣ Columns.content i.ratios from dvd_of_eq (hc i h).symm)
  have he : (π₁.common:ℝ) ≤ 2*R := by
    have hu := Int.natAbs_le_of_dvd_ne_zero (hd π₁ hj).1
      ((hi _ hj).dyad.first_ne (zero_lt_one.trans_le hs.ratios))
    exact LE.le.trans (by simpa using Nat.cast_le (α := ℝ) |>.mpr hu) (hi _ hj).dyad.2.1
  have hl := ways_step (S := I) (fun i => i.left.r) hm he fun i hx =>
    ⟨(hi _ hx).dyad.2.1,(hd i hx).1⟩
  have hr := ways_step (S := I) (fun i => i.right.r) hm he fun i hx =>
    ⟨(hi _ hx).dyad.2.2,(hd i hx).2⟩
  refine (hl.pair hr).mono ?_
  have hu : (1:ℝ) ≤ π₁.common := by exact_mod_cast hm
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg R)]

end
end
end Collisions.Column
