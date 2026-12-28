module

public import MixedCube.SecondSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The cost of a partner with prescribed common data and prime -/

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

variable {D₂ D₃ D₄ : Finset (Row × Row)} {z₃ z₄ z₅ : Row × Row}
  {F₀ : ZMod p₀ → ℂ}


namespace Row.Valid
variable (h₁ : Valid w o)
include h₁

theorem g_le' : (o.g:ℝ) ≤ w.Y^2 := by
  have hh := (step_bound (dvd_mul_right _ o.s) (mul_pos h₁.gp h₁.sp).ne').trans
    (w.dyad_le w.q_high h₁.q)
  exact (le_abs_self _).trans hh

theorem s_le : |(o.s:ℝ)| ≤ w.Y^2 :=
  (step_bound (dvd_mul_left _ o.g) (mul_pos h₁.gp h₁.sp).ne').trans (w.dyad_le w.q_high h₁.q)

theorem t_le : |(o.t:ℝ)| ≤ w.Y^2 :=
  (step_bound (dvd_mul_left _ o.g) (mul_pos h₁.gp h₁.tp).ne').trans (w.dyad_le w.q_high h₁.q')

theorem diff_size : |(o.diff:ℝ)| ≤ w.Y^5 :=
  narrow_diff w.reserve.ytwo (short_bound h₁.s_le (Stage.pool_global h₁.p))
    (short_bound h₁.t_le (Stage.pool_global h₁.l))

theorem r_short : |(o.r:ℝ)| ≤ w.Y^5 :=
  (step_bound (show o.r ∣ o.diff from ⟨_,h₁.rel⟩) h₁.diff_ne).trans h₁.diff_size

end Row.Valid

theorem partner_count (hi : ∀ i ∈ O, i.Valid w) (hj : o.Valid w)
    (hk : ∀ i ∈ O, i.key = o.key) (hp : ∀ i ∈ O, i.p = o.p) :
    (O.card:ℝ) ≤ 2*w.x*(2*w.U*(2*w.U)) := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hd (i) (hm : i ∈ O) : i.diff = o.diff := by
    obtain ⟨_,hs,ht,hl⟩ := key_eq (hk i hm)
    rw [Row.diff,Row.diff,hs,ht,hl,hp i hm]
  have hn := signed_ways (S := O) w.budget Row.n hj.diff_ne
    (hj.diff_size.trans (w.ymono (by decide)))
    fun i hm => by rw [← hd i hm,(hi i hm).rel];exact dvd_mul_left ..
  refine by_fibres hn (by positivity) ?_
  intro j hj S hs he
  have hq (i) (hm : i ∈ S) : i.key = j.key := (hk i (hs hm)).trans (hk j hj).symm
  have ha := ways_arguments (s₀ := S) Row.m (hi j hj).q (hi j hj).qn
    (fun i hm => (hi i (hs hm)).m) fun i hm => by
      obtain ⟨a,b,_⟩ := key_eq (hq i hm)
      rw [← a,← b,← he i hm];exact (hi i (hs hm)).fst
  have hb := ways_arguments (s₀ := S) Row.y (hi j hj).q' (hi j hj).tn
    (fun i hm => (hi i (hs hm)).y) fun i hm => by
      obtain ⟨a,_,b,_⟩ := key_eq (hq i hm)
      rw [← a,← b,← he i hm];exact (hi i (hs hm)).snd
  refine (ha.pair hb).finish fun i hm k hx heq => ?_
  obtain ⟨a,b,c,d⟩ := key_eq ((hq i hm).trans (hq k hx).symm)
  obtain ⟨hu,hv⟩ := Prod.mk.inj heq
  have ht := (he i hm).trans (he k hx).symm
  refine Row.ext a b c d ((hp i (hs hm)).trans (hp k (hs hx)).symm) ?_ ht hu hv
  apply mul_right_cancel₀ (hi k (hs hx)).np.ne'
  rw [← (hi k (hs hx)).rel,← ht,← (hi i (hs hm)).rel,hd i (hs hm),hd k (hs hx)]

end
end
end Collisions.Bilinear
