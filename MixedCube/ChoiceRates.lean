module

public import MixedCube.PatternBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The three small choices for an unrestricted or a tested parameter -/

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

structure Costs (E : ℝ) (I : Finset Pattern) : Prop where
  ell : ∀ π₁ ∈ I, ∀ I₁ ⊆ I, (∀ i ∈ I₁, i.ratios = π₁.ratios) → Ways I₁ Pattern.ell E
  code : ∀ π₁ ∈ I, ∀ I₁ ⊆ I, (∀ i ∈ I₁, i.first = π₁.first ∧ i.last = π₁.last) →
    Ways I₁ Pattern.code (E*E)

theorem all_costs (hu : 1 ≤ K*L) (hi : ∀ i ∈ I, Boxed K G L R J d i) :
    Costs (3*(K*L)) I where
  ell _ _ _ hs _ := ways_abs _ hu fun i hm => (hi i (hs hm)).middle
  code _ _ S hs _ :=
    (ways_abs (S := S) (fun i => i.left.p) hu fun i hm => (hi i (hs hm)).left).pair
      (ways_abs (fun i => i.right.p) hu fun i hm => (hi i (hs hm)).right)

def Probe (Y : ℝ) (Z : Point) :=
  ∀ A : Point, CompactRow Y A → dot A Z ≠ 0 ∧ |((dot A Z:ℤ):ℝ)| ≤ Y^20

theorem tested_costs (hb : Budget Y T) (hz : Probe Y Z)
    (hi : ∀ i ∈ I, CompactRows Y i ∧ Accepts i Z) : Costs (2*T) I := by
  constructor
  · intro j hj S hs he
    have hu := hz j.coeff (hi j hj).1.1
    refine signed_ways hb Pattern.ell hu.1 hu.2 ?_
    intro i hm
    have ht : i.coeff = j.coeff := congrArg (fun A : Point => (A.2,-A.1)) (he i hm)
    rw [← ht]
    exact (hi i (hs hm)).2.1
  · intro j hj S hs he
    have hl := hz j.first (hi j hj).1.2.1
    have hr := hz j.last (hi j hj).1.2.2
    have h₁ := signed_ways (S := S) hb (fun i => i.left.p) hl.1 hl.2 fun i hm => by
      rw [← (he i hm).1]
      exact (hi i (hs hm)).2.2.1
    have h₂ := signed_ways (S := S) hb (fun i => i.right.p) hr.1 hr.2 fun i hm => by
      rw [← (he i hm).2]
      exact (hi i (hs hm)).2.2.2
    exact h₁.pair h₂

theorem Boxed.pos (hs : Scales K G L R J) (hi : Boxed K G L R J d π₁) :
    0 < π₁.common :=
  Int.gcd_pos_of_ne_zero_left _ (hi.dyad.first_ne (zero_lt_one.trans_le hs.ratios))

theorem common_cost (hb : Budget Y T) (hd : d ≠ 0) (hh : |(d:ℝ)| ≤ Y^20)
    (hi : ∀ i ∈ I, Boxed K G L R J d i) : Ways I Pattern.common T := by
  refine ways _ (hb.tau d.natAbs (by simpa using hh)) ?_
  intro i hm
  exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (hi i hm).common,Int.natAbs_ne_zero.mpr hd⟩

end
end
end Collisions.Column
