module

public import MixedCube.ChoiceRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Counting offsets, translations and prime labels -/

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

theorem line_choices (hs : Scales K G L R J) (hi : ∀ i ∈ I, Boxed K G L R J d i)
    (hj : Boxed K G L R J d π₁)
    (hr : ∀ i ∈ I, i.ratios = π₁.ratios) (he : ∀ i ∈ I, i.ell = π₁.ell) :
    Ways I Pattern.offsets (3*K*π₁.common*(1+J/R)) := by
  refine offset_count (A := π₁.ratios) (z := π₁.ell*d) (zero_lt_one.trans_le hs.ratios)
    hj.dyad rfl (hj.pos hs) hs.const (zero_le_one.trans hs.step) ?_
  intro B hm₁
  obtain ⟨i,hm,rfl⟩ := mem_image.mp hm₁
  refine ⟨?_,(hi i hm).offset⟩
  rw [← hr i hm,← he i hm,← (hi i hm).minor]
  simp only [Pattern.offsets,Pattern.ratios,Pattern.minor,det]

def priceAt (K G R J E : ℝ) :=
  E * (3*K*(1+J/R) * (3*(K*J)*(3*(K*J)) * (3*(K*G)*(E*E))))

theorem Scales.positive (hs : Scales K G L R J) :
    0 < K ∧ 0 < G ∧ 0 < L ∧ 0 < R ∧ 0 < J :=
  ⟨zero_lt_one.trans_le hs.const,zero_lt_one.trans_le hs.small,
    zero_lt_one.trans_le hs.primes,zero_lt_one.trans_le hs.ratios,
    zero_lt_one.trans_le hs.step⟩

theorem price_at (hs : Scales K G L R J) (hi : ∀ i ∈ I, Boxed K G L R J d i)
    (ht : Costs E I) (hn : 0 ≤ E) (hp : π₁ ∈ I)
    (h₁ : I₁ ⊆ I) (hr : ∀ i ∈ I₁, i.ratios = π₁.ratios) :
    (I₁.card:ℝ) ≤ π₁.common*priceAt K G R J E := by
  obtain ⟨hk,hg,_,hu,hj⟩ := hs.positive
  rw [priceAt,mul_left_comm,← mul_assoc (π₁.common:ℝ),
    show (π₁.common:ℝ)*(3*K*(1+J/R)) = 3*K*π₁.common*(1+J/R) by ring]
  refine by_fibres (ht.ell _ hp _ h₁ hr) (by positivity) ?_
  intro a ha S ha' he
  have haI := Subset.trans ha' h₁
  have hr' (i) (hm : i ∈ S) := (hr i (ha' hm)).trans (hr a ha).symm
  have hL := line_choices hs (fun i hm => hi i (haI hm)) (hi a (h₁ ha)) hr' he
  have hh : a.common = π₁.common := congrArg Columns.content (hr a ha)
  rw [hh] at hL
  refine by_fibres hL (by positivity) ?_
  intro b hb U hb' hj'
  have hbI := Subset.trans hb' haI
  have htJ := one_le_mul_of_one_le_of_one_le hs.const hs.step
  have hl := ways_abs (S := U) (fun i => i.shifts.1) htJ fun i hm => (hi i (hbI hm)).shift₁
  have hv := ways_abs (S := U) (fun i => i.shifts.2) htJ fun i hm => (hi i (hbI hm)).shift₂
  refine by_fibres (hl.pair hv) (by positivity) ?_
  intro v hv V hv' he'
  have hvI := Subset.trans hv' hbI
  have heq (i) (hm : i ∈ V) := (hr' i (hb' (hv' hm))).trans (hr' v (hb' hv)).symm
  have hjq (i) (hm : i ∈ V) := (hj' i (hv' hm)).trans (hj' v hv).symm
  have hW := ht.code _ (hbI hv) _ hvI (fun i hm => same_rows (heq i hm) (hjq i hm)
    (Prod.ext (congrArg Prod.fst (he' i hm)) (congrArg Prod.snd (he' i hm))))
  have hG := ways_abs (S := V) Pattern.g (one_le_mul_of_one_le_of_one_le hs.const hs.small)
    fun i hm => (hi i (hvI hm)).divisor
  refine (hG.pair hW).finish ?_
  intro i hm j hj hq
  have hh' : i.shifts = j.shifts := (he' i hm).trans (he' j hj).symm
  exact same_pattern ((heq i hm).trans (heq j hj).symm) ((hjq i hm).trans (hjq j hj).symm)
    hh' ((he i (hb' (hv' hm))).trans (he j (hb' (hv' hj))).symm) hq

end
end
end Collisions.Column
