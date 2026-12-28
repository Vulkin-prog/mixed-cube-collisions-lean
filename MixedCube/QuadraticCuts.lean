module

public import MixedCube.ThreeSquares
public import MixedCube.TileEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Integer quadratic cuts at logarithmic cost -/

namespace Collisions.Zero
open Finset Real Filter Complements Plane Columns Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable {E : Triple} {P Q : Point → ℝ} {F G : Point → ℂ} {s : Finset Point}


def Survey (E : Triple) (s : Finset Point) (F : Point → ℂ) (B : ℝ) :=
  ∀ P : Point → ℝ, Split E P → ‖∑ x ∈ s, additive (P x) * F x‖ ≤ B

theorem Survey.linear (hf : Survey E s F B) : Tests s F B := by
  intro t
  apply hf (fun x => dot t (realPt x))
  exact ⟨0,t,0,fun x => by simp [powers]⟩

theorem survey_of_tests (h : ∀ A, Tests s (fun x => additive (powers E A x) * F x) B) :
    Survey E s F B := by
  intro P hp
  obtain ⟨A,t,c,he⟩ := hp
  have hw (x : Point) : additive (P x)*F x =
      additive c * (wave t x * (additive (powers E A x)*F x)) := by
    rw [he,additive_add,additive_add,wave,realPt,dot]
    ring
  simp_rw [hw,← mul_sum]
  rw [norm_mul,additive_norm,one_mul]
  exact h A t

theorem discrete_phase [NeZero m] (j : ZMod m) (a : ℤ) :
    Sampling.Arc.mode j a = additive (-((j.val:ℝ)/m)*(a:ℝ)) := by
  have he : -(j*(a:ZMod m)) = ((-((j.val:ℤ)*a):ℤ):ZMod m) := by simp
  rw [Sampling.Arc.mode,he,additive_iff_char]
  push_cast
  congr 1;ring

theorem Survey.cut (hf : Survey E s F B) {A : Point → ℤ}
    (ha : Split E (fun x => (A x:ℝ))) (hb : ∀ x ∈ s, |A x| ≤ (n:ℤ)) (a : ℤ) :
    Survey E (s.filter fun x => A x < a) F (overhead n * B) := by
  intro P hp
  let m := 2*n+1
  let _ : NeZero m := ⟨by unfold m;omega⟩
  let d := -(n:ℤ)
  let l := min (a-d).toNat m
  have hl : l ≤ m := min_le_right _ _
  let c := Sampling.Arc.coef (d:ZMod m) l
  let V (j : ZMod m) := fun x => P x + -((j.val:ℝ)/m)*(A x:ℝ)
  have he (x : Point) (hx : x ∈ s) :
      (if A x < a then additive (P x)*F x else 0) = ∑ j, c j * (additive (V j x)*F x) := by
    have hu := abs_le.mp (hb x hx)
    have h₁ : d ≤ A x := hu.1
    have h₂ : A x < d+m := by unfold d m;omega
    have ht (j : ZMod m) : c j * (additive (V j x)*F x) =
        (c j * Sampling.Arc.mode j (A x)) * (additive (P x)*F x) := by
      unfold V
      rw [additive_add,discrete_phase];ring
    simp_rw [ht,← sum_mul]
    rw [show (∑ j, c j * Sampling.Arc.mode j (A x)) =
      (if A x < a then 1 else 0) by
        unfold c
        rw [← Sampling.Arc.inversion,match_interval h₁ h₂ hl]
        exact if_congr (by unfold l;omega) rfl rfl]
    split <;> simp
  rw [sum_filter,sum_congr rfl he,sum_comm]
  simp_rw [← mul_sum]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Sampling.Arc.mass (d:ZMod m) hl) hf.linear.nonneg)
  rw [sum_mul]
  exact sum_le_sum fun j _ => (norm_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (hf (V j) (hp.add (ha.smul _))) (norm_nonneg _))

end
end
end Collisions.Zero
