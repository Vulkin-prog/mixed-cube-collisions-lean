module

public import MixedCube.RecoveryData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Recovering both offsets from the directions and the six pinned entries -/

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

structure Locked (π₁ π₂ : Pattern) : Prop where
  primes : π₁.code = π₂.code
  ratios : π₁.ratios = π₂.ratios
  ell : π₁.ell = π₂.ell

namespace Locked

variable (h : Locked π₁ π₂)
include h

theorem eqr : π₁.left.r = π₂.left.r := congrArg Prod.fst h.ratios
theorem eqr' : π₁.right.r = π₂.right.r := congrArg Prod.snd h.ratios
theorem eqp : π₁.left.p = π₂.left.p := congrArg Prod.fst h.primes
theorem eqp' : π₁.right.p = π₂.right.p := congrArg Prod.snd h.primes

theorem share (h₁ : Location a d X Z π₁ s₁ t₁ u₁ n₁)
    (h₂ : Location a d X Z π₂ s₂ t₂ u₂ n₂) (hr : π₁.left.r ≠ 0) :
    n₁ = n₂ ∧ π₁.left.j = π₂.left.j ∧ π₁.right.j = π₂.right.j := by
  have he (A : Point) : π₁.cross A = π₂.cross A := by rw [Pattern.cross,Pattern.cross,h.eqr,h.eqr']
  have hs : s₁ = s₂ := mul_left_cancel₀ h₁.d_ne (by rw [← h₁.fst,← h₂.fst,he])
  have hd : π₁.minor = π₂.minor := by rw [h₁.minor,h₂.minor,h.ell]
  have ht : t₁ = t₂ := mul_left_cancel₀ h₁.den (by rw [← h₁.snd,hd,← h₂.snd,he])
  subst s₂ t₂
  have hu := h₁.u_unique h₂.lower h₂.upper h₂.bezout
  subst u₂
  refine ⟨mul_left_cancel₀ hr ?_,mul_right_cancel₀ h₁.t_pos.ne' ?_,
    mul_right_cancel₀ h₁.t_pos.ne' ?_⟩
  · rw [h₁.line,h.eqr,h₂.line,h.eqp,h.ell]
  · have hh := h₁.left.symm.trans h₂.left
    rw [h.eqr] at hh
    exact add_right_cancel hh
  · have hh := h₁.right.symm.trans h₂.right
    rw [h.eqr'] at hh
    exact add_right_cancel hh

theorem unique (h₁ : Fits Y a d X Z π₁) (h₂ : Fits Y a d X Z π₂)
    (hg : π₁.g = π₂.g) (ha : parallel π₁.first π₂.first) (hb : parallel π₁.last π₂.last) :
    π₁ = π₂ := by
  obtain ⟨s,t,u,n,hl,_,hA,hB⟩ := h₁
  obtain ⟨s',t',u',n',hr,_⟩ := h₂
  obtain ⟨_,hj,hj'⟩ := h.share hl hr hA.nonzero
  have hk := row_unique (v₁ := π₁.left) (v₂ := π₁.right) (v := π₂.left) (w := π₂.right)
    ha h.eqr.symm h.eqr'.symm hj.symm hj'.symm hA.nonzero hl.den
  have hk' := row_unique (last_parallel hb) h.eqr'.symm h.eqr.symm hj'.symm hj.symm hB.nonzero
    (by rw [sub_ne_zero,ne_comm]; exact sub_ne_zero.mp hl.den)
  exact Pattern.ext hg h.ell (Arm.ext h.eqp h.eqr hj hk.symm) (Arm.ext h.eqp' h.eqr' hj' hk'.symm)

end Locked

end
end
end Collisions.Column
