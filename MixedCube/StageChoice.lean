module

public import MixedCube.RawScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # From the size hypotheses to the two amplification parameters -/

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

variable {F₀ : ZMod p₀ → ℂ} {d₀ e₀ k₀ : ℕ}

/-- A common upper bound B for all comparison constants. -/
structure Sizes (ρ Y B M N Q : ℝ) : Prop where
  constant : 1 ≤ B
  m : 0 < M
  n : 0 < N
  q : 0 < Q
  lo : Y^2 ≤ B*(M*N)
  hi : M*N ≤ B*Y^2
  mlo : Y ≤ B*M
  mhi : M ≤ B*Y^(1+radius ρ)
  qlo : Y^(1-below ρ) ≤ Q
  qhi : Q ≤ B*Y^(1+radius ρ)

def Target (B M N : ℝ) (a : ℤ) := a ≠ 0 ∧ |(a:ℝ)| ≤ B*(M*N)

namespace Season
variable {B₀ : ℝ} (h₀ : Season ρ Y)
include h₀

theorem t_lower (hq : Y^(1-below ρ) ≤ Q) : 1 ≤ (Q/Y)^2*Y^cap ρ := by
  have hy := h₀.pos
  have hx : Y^(-below ρ) ≤ Q/Y := by
    rw [le_div_iff₀ hy,mul_comm]
    rw [sub_eq_add_neg,Real.rpow_add hy,Real.rpow_one] at hq
    exact hq
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx 2)
    (show 0 ≤ Y^cap ρ by positivity))
  rw [← Real.rpow_mul_natCast hy.le,← Real.rpow_add hy]
  apply Real.one_le_rpow h₀.one
  unfold cap below
  norm_num
  linarith [h₀.upper]

def choose (h₀ : Season ρ Y) (hc : B₀ ≤ Y^room ρ) (hs : Sizes ρ Y B₀ M N Q) (ha : Target B₀ M N a) :
    Stage where
  Y := Y
  L := Y^(1/4800:ℝ)
  x := Y^room ρ
  P := Y^radius ρ
  A := Y^cap ρ
  S := M/Y
  T := Q/Y
  N := N
  a := a
  large := h₀.large
  reserve := h₀.reserve
  budget := h₀.budget
  log := h₀.log
  spare := h₀.spare
  scale := h₀.scale
  base := Real.one_le_rpow h₀.one (by unfold radius;linarith [h₀.positive])
  sLo := by
    rw [← mul_div_assoc,le_div_iff₀ h₀.pos,one_mul]
    exact hs.mlo.trans (mul_le_mul_of_nonneg_right hc hs.m.le)
  sHi := by
    rw [div_le_iff₀ h₀.pos,mul_assoc,mul_comm (Y^radius ρ)]
    have hh := hs.mhi
    rw [Real.rpow_add h₀.pos,Real.rpow_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hc (by have := h₀.pos;positivity))
  tPos := div_pos hs.q h₀.pos
  tLo := h₀.t_lower hs.qlo
  tHi := by
    rw [div_le_iff₀ h₀.pos,mul_assoc,mul_comm (Y^radius ρ)]
    have hh := hs.qhi
    rw [Real.rpow_add h₀.pos,Real.rpow_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hc (by have := h₀.pos;positivity))
  nLo := by
    rw [← mul_div_assoc,le_div_iff₀ h₀.pos,← sq,mul_assoc,mul_comm N]
    exact hs.lo.trans (mul_le_mul_of_nonneg_right hc (mul_pos hs.m hs.n).le)
  nHi := by
    rw [← mul_div_assoc,div_le_iff₀ h₀.pos,mul_assoc,← sq,mul_comm N]
    exact hs.hi.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  ne := ha.1
  target := by
    rw [mul_div_cancel₀ _ h₀.pos.ne',mul_assoc]
    exact ha.2.trans (mul_le_mul_of_nonneg_right hc (mul_pos hs.m hs.n).le)
  hyperbola := h₀.hyperbola

end Season

end
end
end Collisions.Bilinear
