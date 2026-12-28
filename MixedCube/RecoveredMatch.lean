module

public import MixedCube.PairedRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Exact reparametrization by the common divisor and the reduced ratio -/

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


namespace Row

theorem diff_back (o : Row) : productDiff o.back = o.g*o.diff := by
  simp only [productDiff,back,diff];ring

theorem from_link (hk : o.back ∈ kept w) (hg : 0 < o.g) (hs : 0 < o.s) (ht : 0 < o.t)
    (hst : IsCoprime o.s o.t) (hr : o.r = o.diff/o.n) :
    Valid w o := by
  obtain ⟨hm,hz,h₁,h₂⟩ := mem_kept.mp hk
  have ha : IsCoprime (o.g*o.s) w.a := hm.left.cop
  have hb : IsCoprime (o.g*o.t) w.a := hm.right.cop
  have hc : IsCoprime o.p (o.g*o.s*(o.g*o.t)*o.l) :=
    hm.left.prime.coprime_iff_not_dvd.mpr h₁
  have hd : IsCoprime o.l (o.g*o.s*(o.g*o.t)*o.p) :=
    hm.right.prime.coprime_iff_not_dvd.mpr h₂
  have hv : o.g*o.s*o.t ∣ o.g*o.s*(o.g*o.t) := ⟨o.g,by ring⟩
  have he : o.diff = o.r*o.n := by
    have H := hm.congr
    rw [diff_back] at H
    rw [hr]
    exact (Int.ediv_mul_cancel
      (((show IsCoprime (o.g*o.s) o.n from hm.left.qn).of_mul_left_left.symm).dvd_of_dvd_mul_left H)).symm
  have hn : o.r ≠ 0 := by
    rw [diff_back,he] at hz
    exact left_ne_zero_of_mul (right_ne_zero_of_mul hz)
  refine ⟨hg,hs,ht,hst,hm.left.q,hm.right.q,ha.of_mul_left_left,ha.of_mul_left_right,
    hb.of_mul_left_right,hm.left.p,hm.right.p,hc.of_mul_right_right,
    hc.of_mul_right_left.of_isCoprime_of_dvd_right hv,
    hd.of_mul_right_left.of_isCoprime_of_dvd_right hv,hm.primes,hn,he,
    hm.left.n,hm.left.m,hm.right.m,hm.left.rel,hm.right.rel,hm.left.off,?_⟩
  intro b hb
  apply hm.entry_bounds
  rw [diff_back,he]
  simp only [back]
  linear_combination o.g*o.n*hb

theorem reduce_valid (hk : e₁ ∈ kept w) : Valid w (reduce e₁) := by
  have hm := (mem_kept.mp hk).1
  obtain ⟨hg,hs,ht,hst⟩ := coords hm
  exact from_link (by rw [back_reduce hm];exact hk) hg hs ht hst rfl

def aligned (w : Stage) (o : Row) := piece w.x w.Q (o.g*o.s) = piece w.x w.Q (o.g*o.t)

theorem Valid.kept (h : Valid w o) (hf : aligned w o) (hn : o.y*o.n ≠ w.a) : o.back ∈ Bilinear.kept w := by
  have ha : Sample w o.back.1 :=
    ⟨h.q,h.n,h.m,h.p,h.ga.mul_left h.sa,h.fst,h.off⟩
  have hb : Sample w o.back.2 :=
    ⟨h.q',h.n,h.y,h.l,h.ga.mul_left h.ta,h.snd,hn⟩
  have hd : o.g*o.s*(o.g*o.t) = o.g*(o.g*o.s*o.t) := by ring
  have hu : IsCoprime o.p (o.g*o.s*(o.g*o.t)) := by
    rw [hd];exact h.pc.of_mul_right_left.of_mul_right_left.mul_right h.pc
  have hv : IsCoprime o.l (o.g*o.s*(o.g*o.t)) := by
    rw [hd];exact h.lc.of_mul_right_left.of_mul_right_left.mul_right h.lc
  refine mem_kept.mpr ⟨⟨ha,hb,rfl,?_,hf,h.same⟩,?_,
    ha.prime.coprime_iff_not_dvd.mp (hu.mul_right h.pl),
    hb.prime.coprime_iff_not_dvd.mp (hv.mul_right h.pl.symm)⟩
  · rw [diff_back,h.rel]
    exact dvd_mul_of_dvd_right (dvd_mul_left ..) _
  rw [diff_back,h.rel]
  exact mul_ne_zero h.gp.ne' (mul_ne_zero h.rn (pos_dyad h.n).ne')

end Row

end
end
end Collisions.Bilinear
