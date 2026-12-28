module

public import MixedCube.WeightedChoices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Choosing the last prime and second argument after fixing the ratio -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ μ : Type*} {s₀ t₀ : Finset ι} {f : ι → κ} {g₀ : ι → μ}
  {a b c d p q r s t u v g k l m n z e j h : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ S ρ : ℝ} {p₀ m₀ i₀ j₀ : ℕ}

variable {w : Stage} {e₁ e₂ e₃ : Link} {z₁ z₂ : Atom} {F ξ γ : ℤ → ℂ}
  {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
  {m₁ m₂ n₁ n₂ q₁ q₂ p₁ p₂ r₁ r₂ j₁ j₂ k₁ k₂ b₁ b₂ : ℤ}

variable {I₁ I₂ I₃ : Finset Link} {F₁ F₂ : Finset Atom} {w₁ w₂ : Stage}
  {l₁ l₂ u₁ u₂ s₁ s₂ t₁ t₂ : ℤ}

variable {o o₁ o₂ o₃ : Row} {O O₁ O₂ : Finset Row} {r₀ : ℤ}


def entry (o : Row) := ((o.m,o.n),(o.g*o.s,o.g))
def fixed (o : Row) := (entry o,o.r,o.l)

theorem entry_eq (hi : o₁.Valid w) (he : entry o₁ = entry o₂) :
    o₁.m = o₂.m ∧ o₁.n = o₂.n ∧ o₁.g = o₂.g ∧ o₁.s = o₂.s := by
  simp only [entry,Prod.mk.injEq] at he
  refine ⟨he.1.1,he.1.2,he.2.2,mul_left_cancel₀ hi.gp.ne' ?_⟩
  rw [he.2.1,he.2.2]

theorem fixed_rel (hi : o₁.Valid w) (hj : o₂.Valid w) (he : fixed o₁ = fixed o₂) :
    o₁.s*(o₁.p-o₂.p) = (o₁.t-o₂.t)*o₁.l := by
  obtain ⟨h,h'⟩ := Prod.mk.inj he
  obtain ⟨_,hn,_,hs⟩ := entry_eq hi h
  obtain ⟨hr,hl⟩ := Prod.mk.inj h'
  have ht := hi.rel
  rw [Row.diff,hn,hs,hr,hl] at ht
  have hu := hj.rel
  rw [Row.diff] at hu
  rw [hs,hl]
  linarith

theorem fixed_t (hi : o₁.Valid w) (hj : o₂.Valid w) (he : fixed o₁ = fixed o₂)
    (hp : o₁.p = o₂.p) : o₁.t = o₂.t := by
  have ht := fixed_rel hi hj he
  rw [hp,sub_self,mul_zero] at ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_right hi.lp.ne')

theorem fixed_count (hi : ∀ i ∈ O, i.Valid w)
    (he : ∀ i ∈ O, ∀ j ∈ O, fixed i = fixed j) :
    (O.card:ℝ) ≤ 65*(2*w.U) := by
  rcases O.eq_empty_or_nonempty with h|⟨a,ha⟩
  · have := w.up;rw [h,card_empty,Nat.cast_zero];positivity
  have hp := ways_prime (s₀ := O) Row.p (hi a ha).l (fun i hm => (hi i hm).p) fun i hm j hj => by
    have hl := (Prod.mk.inj (Prod.mk.inj (he i hm a ha)).2).2
    rw [← hl]
    apply (hi i hm).sl.symm.dvd_of_dvd_mul_left
    rw [fixed_rel (hi i hm) (hi j hj) (he i hm j hj)];exact dvd_mul_left ..
  have := w.up
  refine by_fibres hp (by positivity) ?_
  intro j hj S hs he'
  have hq (i) (hm : i ∈ S) : i.g*i.t = j.g*j.t := by
    obtain ⟨_,_,hg,_⟩ := entry_eq (hi i (hs hm)) (Prod.mk.inj (he i (hs hm) j hj)).1
    rw [hg,fixed_t (hi i (hs hm)) (hi j hj) (he i (hs hm) j hj) (he' i hm)]
  have hy := ways_arguments (s₀ := S) Row.y (hi j hj).q' (hi j hj).tn
    (fun i hm => (hi i (hs hm)).y) fun i hm => by
      have hn := (entry_eq (hi i (hs hm)) (Prod.mk.inj (he i (hs hm) j hj)).1).2.1
      rw [← hq i hm,← hn];exact (hi i (hs hm)).snd
  refine hy.finish fun i hm k hk heq => ?_
  have h₀ := he i (hs hm) k (hs hk)
  have hc := (he' i hm).trans (he' k hk).symm
  obtain ⟨hr,hl⟩ := Prod.mk.inj (Prod.mk.inj h₀).2
  obtain ⟨hm',hn,hg,hs'⟩ := entry_eq (hi i (hs hm)) (Prod.mk.inj h₀).1
  exact Row.ext hg hs' (fixed_t (hi i (hs hm)) (hi k (hs hk)) h₀ hc) hl hc hr hn hm' heq

theorem Row.Valid.hpos (h : o.Valid w) : 0 < o.height :=
  Int.gcd_pos_of_ne_zero_left _ h.mp.ne'

end
end
end Collisions.Bilinear
