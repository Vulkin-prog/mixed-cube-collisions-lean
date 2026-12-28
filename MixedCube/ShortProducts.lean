module

public import MixedCube.ShortBins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The first matching and a positive lower bound for each recovered entry -/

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


def firstPairs (w : Stage) := matching (atoms w) (tag w)

structure Match (w : Stage) (e : Link) : Prop where
  left : Sample w e.1
  right : Sample w e.2
  same : e.1.n = e.2.n
  congr : e.1.n ∣ productDiff e
  moduli : piece w.x w.Q e.1.q = piece w.x w.Q e.2.q
  primes : piece w.x w.L e.1.p = piece w.x w.L e.2.p

theorem mem_firstPairs : e₁ ∈ firstPairs w ↔ Match w e₁ := by
  simp only [firstPairs,mem_matching,mem_atoms,tag,key,Prod.mk.injEq]
  constructor
  · rintro ⟨hl,hr,⟨hn,he⟩,hq,hp⟩
    rw [← hn] at he
    exact ⟨hl,hr,hn,(Int.modEq_iff_dvd.mp (Int.ModEq.symm he)),hq,hp⟩
  intro h
  refine ⟨h.left,h.right,⟨h.same,?_⟩,h.moduli,h.primes⟩
  rw [← h.same]
  exact (Int.modEq_iff_dvd.mpr h.congr).symm

namespace Match
variable (h₁ : Match w e₁)
include h₁

theorem close : w.x*|(productDiff e₁:ℝ)| ≤ w.Q*w.L/2 := by
  have ht := piece_close w.xp w.qp h₁.moduli
  have hu := piece_close w.xp w.lp h₁.primes
  have ha := mul_le_mul ht h₁.left.psize.2 (w.lp.trans h₁.left.psize.1).le
    (by have := w.qp;positivity)
  have hb := mul_le_mul hu h₁.right.qsize.2 (w.qp.trans h₁.right.qsize.1).le
    (by have := w.lp;positivity)
  have he : (productDiff e₁:ℝ) = ((e₁.1.q:ℝ)-e₁.2.q)*e₁.1.p +
      ((e₁.1.p:ℝ)-e₁.2.p)*e₁.2.q := by unfold productDiff;push_cast;ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) w.xp.le).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (w.lp.trans h₁.left.psize.1),abs_of_pos (w.qp.trans h₁.right.qsize.1)]
  linarith [mul_pos w.qp w.lp]

theorem margin :
    |(w.a:ℝ)*(productDiff e₁:ℝ)| ≤ w.Q*w.L*(e₁.1.m:ℝ)*e₁.1.n/2 := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  rw [abs_mul]
  have hm := mul_le_mul h₁.left.msize.1.le h₁.left.nsize.1.le w.np.le
    (w.mp.trans h₁.left.msize.1).le
  have hh := mul_le_mul_of_nonneg_left h₁.close (mul_pos w.mp w.np).le
  have ha : |(w.a:ℝ)| ≤ w.x*w.M*w.N := w.target
  exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans (by
    linarith [mul_le_mul_of_nonneg_left hm (mul_pos w.qp w.lp).le])

theorem entry_bounds (he : e₁.1.q*b*e₁.1.n =
    e₁.2.q*e₁.2.p*e₁.1.m*e₁.1.n + w.a*productDiff e₁) :
    w.L*w.M/4 ≤ (b:ℝ) ∧ (b:ℝ) ≤ 512*w.L*w.M := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hq := w.qp.trans h₁.left.qsize.1
  have hn := w.np.trans h₁.left.nsize.1
  have hm := w.mp.trans h₁.left.msize.1
  have ht := mul_pos hq hn
  have hl := mul_le_mul h₁.right.qsize.1.le h₁.right.psize.1.le w.lp.le
    (w.qp.trans h₁.right.qsize.1).le
  have hu := mul_le_mul h₁.right.qsize.2 h₁.right.psize.2 (w.lp.trans h₁.right.psize.1).le
    (by positivity)
  have hs := congrArg (Int.cast (R := ℝ)) he
  push_cast at hs
  obtain ⟨ha,hb⟩ := abs_le.mp h₁.margin
  have hh := mul_pos (mul_pos w.lp w.mp) hn
  constructor
  · apply le_of_mul_le_mul_left _ ht
    linarith [mul_le_mul_of_nonneg_right h₁.left.qsize.2 hh.le,
      mul_le_mul_of_nonneg_right hl (mul_pos hm hn).le,
      mul_le_mul_of_nonneg_right h₁.left.msize.1.le (mul_pos (mul_pos w.qp w.lp) hn).le]
  apply le_of_mul_le_mul_left _ ht
  linarith [mul_le_mul_of_nonneg_right h₁.left.qsize.1.le hh.le,
    mul_le_mul_of_nonneg_right hu (mul_pos hm hn).le,
    mul_le_mul_of_nonneg_right h₁.left.msize.2 (mul_pos (mul_pos w.qp w.lp) hn).le,
    mul_pos w.qp hh]

end Match

end
end
end Collisions.Bilinear
