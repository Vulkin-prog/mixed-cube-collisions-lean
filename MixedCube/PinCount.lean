module

public import MixedCube.PinDivisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Counting the moduli after both prime and ratio pairs are fixed -/

namespace Collisions.Column
open Finset Real Filter Complements Plane Rows Amplification
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology

variable {ι κ μ : Type*} {S : Finset ι} {f : ι → κ} {g : ι → μ}
  {a b c d p q r s t u v w i j k l m n x y z : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ : ℝ} {e o : ℕ}

variable {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
    {s₁ s₂ t₁ t₂ u₁ u₂ n₁ n₂ : ℤ}

variable (h : Small Y a X Z) (hb : Budget Y T)
    (hi : ∀ i ∈ I, Fits Y a d X Z i)
    (he : ∀ i ∈ I, ∀ j ∈ I, parallel i.first j.first ∧ parallel i.last j.last)
include h hb hi he

theorem final_count (hi' : Fits Y a d X Z π₁) (hl : ∀ i ∈ I, Locked i π₁) :
    (I.card:ℝ) ≤ 2*T := by
  obtain ⟨_,_,_,n,hn,hs,_⟩ := hi'
  have hg := signed_ways (S := I) hb Pattern.g (sub_ne_zero.mpr hn.exc)
    (diff_size h.large h.X₁ hs h.target) (fun i hm => (hi i hm).common_g hn (hl i hm))
  refine hg.finish fun i hm j hj hh => Locked.unique ?_ (hi i hm) (hi j hj) hh
    (he i hm j hj).1 (he i hm j hj).2
  obtain ⟨a,b,c⟩ := hl i hm
  obtain ⟨x,y,z⟩ := hl j hj
  exact ⟨a.trans x.symm,b.trans y.symm,c.trans z.symm⟩

theorem ell_count (hc : ∀ i ∈ I, i.code = π₁.code)
    (hr : ∀ i ∈ I, i.ratios = π₁.ratios) (hp : Fits Y a d X Z π₁) :
    (I.card:ℝ) ≤ (2*T)^2 := by
  have ht := hb.pos
  have hn : π₁.cross Z ≠ 0 := by obtain ⟨_,_,_,_,hl,_⟩ := hp;exact hl.cross_ne
  have hl := signed_ways (S := I) hb Pattern.ell hn (h.cross_size hp)
    (fun i hm => (hi i hm).ell_div (hr i hm))
  rw [sq]
  refine by_fibres (S := I) (f := Pattern.ell) (V := 2*T) hl (by positivity) ?_
  intro j hj S hs he'
  exact final_count (I := S) (π₁ := j) h hb (fun i hm => hi i (hs hm))
    (fun i hm k hk => he i (hs hm) k (hs hk)) (hi j hj) (fun i hm =>
      ⟨(hc i (hs hm)).trans (hc j hj).symm,(hr i (hs hm)).trans (hr j hj).symm,he' i hm⟩)

theorem ratio_count (hc : ∀ i ∈ I, i.code = π₁.code) (hp : Fits Y a d X Z π₁) :
    (I.card:ℝ) ≤ (2*T)^4 := by
  obtain ⟨_,_,_,_,_,_,h₁,h₂⟩ := hp
  have ha := signed_ways (S := I) hb (fun i : Pattern => i.left.r) (sub_ne_zero.mpr h₁.exclude)
    (diff_size h.large h₁.primeSize h.X₁ h.Z₁) (fun i hm => ((hi i hm).ratios (hc i hm)).1)
  have hc' := signed_ways (S := I) hb (fun i : Pattern => i.right.r) (sub_ne_zero.mpr h₂.exclude)
    (diff_size h.large h₂.primeSize h.X₂ h.Z₂) (fun i hm => ((hi i hm).ratios (hc i hm)).2)
  rw [show (2*T)^4 = (2*T*(2*T)) * (2*T)^2 by ring]
  refine by_fibres (S := I) (V := (2*T)^2) (ha.pair hc') (sq_nonneg _) ?_
  intro j hj S hs he'
  exact ell_count (I := S) (π₁ := j) h hb (fun i hm => hi i (hs hm)) (fun i hm k hk => he i (hs hm) k (hs hk))
    (fun i hm => (hc i (hs hm)).trans (hc j hj).symm) he' (hi j hj)

end
end
end Collisions.Column
