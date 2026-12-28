module

public import MixedCube.MatchingFibres
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Equal products and the two prime divisibility obstructions -/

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


def equalCost (w : Stage) := ((6*w.Q)*(192*w.L)*(6*w.N))*(2*w.x*(4*w.U^2))
def badCost (w : Stage) := ((6*w.Q)*(6*w.Q)*(192*w.L))*(2*w.x*(2*w.x*(4*w.U^2)))

theorem equal_products (hi : ∀ i ∈ I₁, Match w i)
    (hn : ∀ i ∈ I₁, productDiff i = 0) : (I₁.card:ℝ) ≤ equalCost w := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have ha := dyad_ways (s₀ := I₁) (fun i => i.1.q) w.qone (fun i hm => (hi i hm).left.q)
  have hb := Stage.pool_ways (s₀ := I₁) (fun i => i.1.p) (fun i hm => (hi i hm).left.p)
  have hc := dyad_ways (s₀ := I₁) (fun i => i.1.n) w.none (fun i hm => (hi i hm).left.n)
  unfold equalCost
  refine by_fibres ((ha.pair hb).pair hc) (by positivity) ?_
  intro e he I hI heq
  have ht := (hi e he).left
  have hk (i) (hm : i ∈ I) : e.1.q*e.1.p = i.2.q*i.2.p := by
    obtain ⟨hq,hp⟩ := Prod.mk.inj (Prod.mk.inj (heq i hm)).1
    rw [← hq,← hp];exact sub_eq_zero.mp (hn i (hI hm))
  have hv := signed_ways (S := I) w.budget (fun i => i.2.q)
    (mul_pos ht.qpos ht.ppos).ne' (ht.product.trans (w.ymono (by decide)))
    fun i hm => ⟨_,hk i hm⟩
  refine by_fibres hv (by positivity) ?_
  intro j hj S hs hq
  refine match_finish (fun i hm => hi i (hI (hs hm))) (hi j (hI hj)) ?_
    (fun i hm => (Prod.mk.inj (heq i (hs hm))).2)
  intro i hm
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (Prod.mk.inj ((heq i (hs hm)).trans (heq j hj).symm)).1
  have hh := (hk i (hs hm)).symm.trans (hk j hj)
  rw [hq i hm] at hh
  exact Prod.ext (Prod.ext h₁ (hq i hm))
    (Prod.ext h₂ (mul_left_cancel₀ (hi j (hI hj)).right.qpos.ne' hh))

theorem obstruction_1 (hi : ∀ i ∈ I₁, Match w i)
    (hn : ∀ i ∈ I₁, productDiff i ≠ 0)
    (hh : ∀ i ∈ I₁, i.1.p ∣ i.1.q*i.2.q*i.2.p) :
    (I₁.card:ℝ) ≤ badCost w := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have ha := dyad_ways (s₀ := I₁) (fun i => i.1.q) w.qone (fun i hm => (hi i hm).left.q)
  have hb := dyad_ways (s₀ := I₁) (fun i => i.2.q) w.qone (fun i hm => (hi i hm).right.q)
  have hc := Stage.pool_ways (s₀ := I₁) (fun i => i.2.p) (fun i hm => (hi i hm).right.p)
  unfold badCost
  refine by_fibres ((ha.pair hb).pair hc) (by positivity) ?_
  intro e he I hI heq
  have ht := hi e he
  have hu : |((e.1.q*e.2.q*e.2.p:ℤ):ℝ)| ≤ w.Y^20 := by
    rw [Int.cast_mul,abs_mul]
    refine (mul_le_mul (short_bound ht.left.qglob ht.right.qglob) ht.right.pglob
      (abs_nonneg _) (by positivity)).trans ?_
    rw [← pow_add];exact w.ymono (by decide)
  have hz : e.1.q*e.2.q*e.2.p ≠ 0 := (mul_pos (mul_pos ht.left.qpos ht.right.qpos) ht.right.ppos).ne'
  have hv := signed_ways (S := I) w.budget (fun i => i.1.p) hz hu fun i hm => by
    obtain ⟨hq,hp⟩ := Prod.mk.inj (heq i hm)
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hq
    rw [← h₁,← h₂,← hp];exact hh i (hI hm)
  refine by_fibres hv (by positivity) ?_
  intro j hj S hs he'
  refine match_off (fun i hm => hi i (hI (hs hm))) (hi j (hI hj)) (hn j (hI hj)) ?_
  intro i hm
  obtain ⟨hq,hp⟩ := Prod.mk.inj ((heq i (hs hm)).trans (heq j hj).symm)
  exact Prod.ext hq (Prod.ext (he' i hm) hp)

theorem obstruction_2 (hi : ∀ i ∈ I₁, Match w i)
    (hn : ∀ i ∈ I₁, productDiff i ≠ 0)
    (hh : ∀ i ∈ I₁, i.2.p ∣ i.1.q*i.2.q*i.1.p) :
    (I₁.card:ℝ) ≤ badCost w := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have ha := dyad_ways (s₀ := I₁) (fun i => i.1.q) w.qone (fun i hm => (hi i hm).left.q)
  have hb := dyad_ways (s₀ := I₁) (fun i => i.2.q) w.qone (fun i hm => (hi i hm).right.q)
  have hc := Stage.pool_ways (s₀ := I₁) (fun i => i.1.p) (fun i hm => (hi i hm).left.p)
  unfold badCost
  refine by_fibres ((ha.pair hb).pair hc) (by positivity) ?_
  intro e he I hI heq
  have ht := hi e he
  have hu : |((e.1.q*e.2.q*e.1.p:ℤ):ℝ)| ≤ w.Y^20 := by
    rw [Int.cast_mul,abs_mul]
    refine (mul_le_mul (short_bound ht.left.qglob ht.right.qglob) ht.left.pglob
      (abs_nonneg _) (by positivity)).trans ?_
    rw [← pow_add];exact w.ymono (by decide)
  have hz : e.1.q*e.2.q*e.1.p ≠ 0 := (mul_pos (mul_pos ht.left.qpos ht.right.qpos) ht.left.ppos).ne'
  have hv := signed_ways (S := I) w.budget (fun i => i.2.p) hz hu fun i hm => by
    obtain ⟨hq,hp⟩ := Prod.mk.inj (heq i hm)
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hq
    rw [← h₁,← h₂,← hp];exact hh i (hI hm)
  refine by_fibres hv (by positivity) ?_
  intro j hj S hs he'
  refine match_off (fun i hm => hi i (hI (hs hm))) (hi j (hI hj)) (hn j (hI hj)) ?_
  intro i hm
  obtain ⟨hq,hp⟩ := Prod.mk.inj ((heq i (hs hm)).trans (heq j hj).symm)
  exact Prod.ext hq (Prod.ext hp (he' i hm))

end
end
end Collisions.Bilinear
