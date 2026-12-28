module

public import MixedCube.RowScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Boxes and the nonzero minor at the exact sizes used in the counts -/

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

namespace Live
variable (h₁ : Live w G R z₃)
include h₁


theorem difference : |((z₃.1.p-z₃.2.p:ℤ):ℝ)| ≤ w.x*w.L := by
  rw [Int.cast_sub]
  refine (abs_sub ..).trans ?_
  have hi := Stage.pool_le h₁.fst.p
  have hj := Stage.pool_le h₁.snd.p
  linarith [mul_le_mul_of_nonneg_right (by linarith [w.large] : 128 ≤ w.x) w.lp.le]

theorem common_bound : ((pairTag w z₃).common:ℝ) ≤ w.x*w.L := by
  have ht := (step_bound h₁.common_gap (sub_ne_zero.mpr h₁.different)).trans h₁.difference
  simpa using ht

theorem dyadic : Dyadic R (pairTag w z₃).ratios :=
  ⟨(mem_part.mp h₁.left).2.2.2.1,(mem_part.mp h₁.left).2.2.2.2.le,
    (mem_part.mp h₁.right).2.2.2.2.le⟩

theorem right_large : R ≤ |(z₃.2.r:ℝ)| := (mem_part.mp h₁.right).2.2.2.1

theorem d_size (h₀ : Band w G R J) :
    |(minor z₃:ℝ)| ≤ w.x*R*J/w.L := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hp : 0 < (z₃.1.s:ℝ) := by exact_mod_cast h₁.fst.sp
  have hm (o : Row) (ho : o.Valid w) : |(o.m:ℝ)| ≤ 2*w.M := by
    rw [abs_of_pos (by exact_mod_cast ho.mp : 0 < (o.m:ℝ))]
    exact (mem_dyad.mp ho.m).2
  have he : |(minor z₃:ℝ)| * z₃.1.s ≤ 8*R*w.M := by
    rw [← abs_of_pos hp,← abs_mul,← Int.cast_mul,← h₁.minor_eq.1,firstMinor,Int.cast_sub,
      Int.cast_mul,Int.cast_mul]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul h₁.dyadic.2.2 (hm _ h₁.fst) (abs_nonneg _) (by positivity))
      (mul_le_mul h₁.dyadic.2.1 (hm _ h₁.snd) (abs_nonneg _) (by positivity))).trans_eq (by ring)
  rw [le_div_iff₀ w.lp]
  apply le_of_mul_le_mul_right _ hp
  have hj := h₀.J_size h₁.left h₁.fst.q h₁.fst.sp
  linarith [mul_le_mul_of_nonneg_right he w.lp.le,
    mul_le_mul_of_nonneg_left hj hR.le,
    mul_le_mul_of_nonneg_right (by linarith [w.large] : 16 ≤ w.x)
      (show 0 ≤ R*J*z₃.1.s by positivity)]

theorem boxed (h₀ : Band w G R J) :
    Boxed w.x G w.L R J (minor z₃) (pairTag w z₃) := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hh (p) (hp : p ∈ w.pool) : |(p:ℝ)| ≤ w.x*w.L :=
    (Stage.pool_le hp).trans (mul_le_mul_of_nonneg_right (by linarith [w.large]) w.lp.le)
  have he : 1280 ≤ w.x := by linarith [w.large]
  refine ⟨h₁.dyadic,h₁.common_minor,h₁.common_bound,?_,hh _ h₁.fst.l,hh _ h₁.fst.p,
    hh _ h₁.snd.p,h₁.minor_eq.2,?_,?_,?_⟩
  · exact (mem_part.mp h₁.left).2.2.1.2.le.trans
      (mul_le_mul_of_nonneg_right (by linarith) hG.le)
  · exact (h₀.offset_size h₁.left).trans (mul_le_mul_of_nonneg_right
      (by linarith) (by positivity))
  · exact (h₀.shift_size h₁.left).trans (mul_le_mul_of_nonneg_right he hJ.le)
  exact (h₀.shift_size h₁.right).trans (mul_le_mul_of_nonneg_right he hJ.le)

end Live

end
end
end Collisions.Bilinear
