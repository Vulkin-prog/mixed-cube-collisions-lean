module

public import MixedCube.MeanCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Separate counts on both projections of the active set -/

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

variable {D₂ : Finset (Pattern × Pattern)} {m₀ : Pattern × Pattern → ℕ}
    {F : (i : Pattern × Pattern) → Finset (Residue (m₀ i))}

def Eligible (Y K G L R J : ℝ) (c d : ℤ) (X : Point) (i : Pattern) :=
  Boxed K G L R J d i ∧ CompactRows Y i ∧ Active c d X i

structure Retained (Y K G L R J : ℝ) (c d : ℤ) (D₂ : Finset (Pattern × Pattern))
    {m₀ : Pattern × Pattern → ℕ}
    (F : (i : Pattern × Pattern) → Finset (Residue (m₀ i))) : Prop where
  period : ∀ i ∈ D₂, 0 < m₀ i ∧ (m₀ i:ℝ) ≤ Y
  test : ∀ i ∈ D₂, ∀ X, red (m₀ i) X ∈ F i → Visible X d ∧
    Eligible Y K G L R J c d X i.1 ∧ Eligible Y K G L R J c d X i.2

theorem pair_square {S : Finset (Pattern × Pattern)} {P : Pattern → Prop}
    (hm : ∀ i ∈ S, P i.1 ∧ P i.2) (hb : ∀ I : Finset Pattern, (∀ i ∈ I, P i) → (I.card:ℝ) ≤ H) :
    (S.card:ℝ) ≤ H^2 := by
  have ha : Ways S Prod.fst H := by
    refine hb _ ?_
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (hm _ hj).1
  have ha' : Ways S Prod.snd H := by
    refine hb _ ?_
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (hm _ hj).2
  rw [sq]
  exact (ha.pair ha').finish fun _ _ _ _ h => h

theorem joint (hy : 2 ≤ Y) (hs : Scales K G L R J) (hb : Budget Y T)
    (hd : d ≠ 0) (hh : |(d:ℝ)| ≤ Y^20) (hu : |(d:ℝ)| ≤ K*R*J/L)
    (hc : 0 < c) (hl : (c:ℝ) ≤ Y^2) (ht : Retained Y K G L R J c d D₂ F) :
    (∑ i ∈ D₂, density (F i)) ≤ 4*testBound K T G R J c d ^ 2 := by
  have he := Nat.floor_pos.mpr hb.scale
  refine mean_count (Y := Y) F he (fun i hi =>
    ⟨(ht.period i hi).1,Nat.le_floor (ht.period i hi).2⟩) ?_
  intro X hx
  have hp := probe_high hy (Nat.floor_le (zero_le_one.trans hb.scale)) hc hl hx
  let S := D₂.filter (fun i => red (m₀ i) X ∈ F i)
  have he' (i) (hm : i ∈ S) :=
    ht.test i (mem_filter.mp hm).1 X (mem_filter.mp hm).2
  rcases S.eq_empty_or_nonempty with h₀|⟨j,hj⟩
  · change (S.card:ℝ) ≤ _
    rw [h₀,card_empty,Nat.cast_zero]
    positivity
  refine pair_square (P := Eligible Y K G L R J c d X) (fun i hi => (he' i hi).2) ?_
  intro I hI
  exact active_bound hs hb hd hh (fun i hi => (hI i hi).1) (he' j hj).1 hc hu hp
    (fun i hi => (hI i hi).2)

end
end
end Collisions.Column
