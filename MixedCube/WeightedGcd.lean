module

public import MixedCube.WeightedRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Summing the common divisor as a weight in the first count -/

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


def firstPrice (w : Stage) (R : ℝ) :=
  (6*w.M*(6*w.N)) * ((2*w.x*(2*w.x)) * (2*w.x*(3*R*(192*w.L)*(65*(2*w.U)))))

theorem one_height (hi : ∀ i ∈ O, i.Valid w) (he : ∀ i ∈ O, ∀ j ∈ O, entry i = entry j)
    (hj : o.Valid w) (hh : ∀ i ∈ O, i.height = o.height)
    (hr : 0 ≤ R) (hu : ∀ i ∈ O, |(i.r:ℝ)| ≤ R) :
    (∑ i ∈ O, (i.height:ℝ)) ≤ 3*R*(192*w.L)*(65*(2*w.U)) := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hp := hj.hpos
  have ha := ways_multiples (s₀ := O) Row.r hr
    (by exact_mod_cast hp.ne' : (o.height:ℤ) ≠ 0) hu (fun i hm => (hi i hm).rn)
    fun i hm => by rw [← hh i hm];exact Int.gcd_dvd_right _ _
  have hb := Stage.pool_ways (s₀ := O) Row.l (fun i hm => (hi i hm).l)
  have hc := by_fibres (ha.pair hb) (by positivity : 0 ≤ 65*(2*w.U)) fun j _ S hs he' =>
    fixed_count (fun i hm => hi i (hs hm)) fun i hm k hk =>
      Prod.ext (he i (hs hm) k (hs hk)) ((he' i hm).trans (he' k hk).symm)
  rw [Int.cast_natCast,Nat.abs_cast] at hc
  rw [sum_congr rfl (fun i hi => Nat.cast_inj (R := ℝ) |>.mpr (hh i hi)),
    sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans_eq (by field_simp)

theorem one_entry (hi : ∀ i ∈ O, i.Valid w) (hj : o.Valid w) (he : ∀ i ∈ O, entry i = entry o)
    (hr : 0 ≤ R) (hu : ∀ i ∈ O, |(i.r:ℝ)| ≤ R) :
    (∑ i ∈ O, (i.height:ℝ)) ≤ 2*w.x*(3*R*(192*w.L)*(65*(2*w.U))) := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have ha := signed_ways (S := O) w.budget (fun i => (i.height:ℤ)) hj.mp.ne'
    ((w.dyad_le w.m_high hj.m).trans (w.ymono (by decide)))
    fun i hm => by rw [← (entry_eq (hi i hm) (he i hm)).1];exact Int.gcd_dvd_left ..
  refine sum_choices ha (by positivity) ?_
  intro j hj S hs he'
  exact one_height (fun i hm => hi i (hs hm))
    (fun i hm k hk => (he i (hs hm)).trans (he k (hs hk)).symm) (hi j hj)
    (fun i hm => Int.ofNat_injective (he' i hm)) hr (fun i hm => hu i (hs hm))

theorem first_count (hi : ∀ i ∈ O, i.Valid w)
    (hr : 0 ≤ R) (hu : ∀ i ∈ O, |(i.r:ℝ)| ≤ R) :
    (∑ i ∈ O, (i.height:ℝ)) ≤ firstPrice w R := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have ha := dyad_ways (s₀ := O) Row.m w.mone (fun i hm => (hi i hm).m)
  have hb := dyad_ways (s₀ := O) Row.n w.none (fun i hm => (hi i hm).n)
  unfold firstPrice
  refine sum_choices (ha.pair hb) (by positivity) ?_
  intro j hj S hs he
  have hd := (hi j hj).fst_size
  have hn := sub_ne_zero.mpr (hi j hj).off
  have he' (i) (hm : i ∈ S) : i.g*i.s ∣ j.m*j.n-w.a := by
    obtain ⟨hm',hn'⟩ := Prod.mk.inj (he i hm)
    rw [← hm',← hn'];exact (hi i (hs hm)).fst
  have hc := signed_ways (S := S) w.budget (fun i => i.g*i.s) hn hd he'
  have hg := signed_ways (S := S) w.budget Row.g hn hd (fun i hm => dvd_of_mul_right_dvd (he' i hm))
  refine sum_choices (hc.pair hg) (by positivity) ?_
  intro k hk I hI he''
  exact one_entry (fun i hm => hi i (hs (hI hm))) (hi k (hs hk))
    (fun i hm => Prod.ext ((he i (hI hm)).trans (he k hk).symm) (he'' i hm))
    hr (fun i hm => hu i (hs (hI hm)))

end
end
end Collisions.Bilinear
