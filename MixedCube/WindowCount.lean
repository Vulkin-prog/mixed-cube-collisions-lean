module

public import MixedCube.SideTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Counting Bezout variables for fixed offsets and ratios -/

namespace Collisions.Second
open Finset Real Filter Complements Plane Rows Amplification Column
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology

variable {ι κ μ : Type*} {S : Finset ι} {f : ι → κ} {g : ι → μ}
  {a b c d p q r s t u v w i j k l m n x y z : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ : ℝ} {e o : ℕ}

variable {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
    {s₁ s₂ t₁ t₂ u₁ u₂ n₁ n₂ : ℤ}

variable {M₀ D₀ E₀ s₀ h : ℕ} {P : Finset Point} {B₀ : ℝ} {a₁ a₂ : ℤ}

variable {b₁ b₂ b₃ : Base} {F F₁ F₂ F₃ F₄ : Finset Base} {w₁ w₂ : Summand}
    {U₁ U₂ : Finset Summand}

structure Bin (K G L R J B₀ : ℝ) : Prop extends Scales K G L R J where
  length : 1 ≤ B₀
  aspect : 1/L^3 ≤ J/R
  ready : Ready L

variable (hs : Bin K G L R J B₀) (h₁ : Range Y K G L R J B₀ a b₁)
include hs h₁

theorem Range.modulus_pos : 0 < b₁.step ∧ 0 < b₁.three.natAbs := by
  obtain ⟨_,_,hl,hr,_⟩ := hs.toScales.positive
  refine ⟨Int.lcm_pos (h₁.boxed.dyad.first_ne hr) ?_,Nat.cast_pos.mp
    (lt_of_lt_of_le (by positivity) h₁.bottom)⟩
  intro hz
  have hh := h₁.large
  rw [hz,Int.cast_zero,abs_zero] at hh
  linarith

theorem Range.modulus_bound : R^2*L^3 ≤ b₁.common*(b₁.modulus:ℝ) := by
  obtain ⟨_,_,hl,hr,_⟩ := hs.toScales.positive
  have hh : (b₁.common:ℝ)*b₁.step = |(b₁.left.r:ℝ)| *  |(b₁.right.r:ℝ)| := by
    rw [Base.common,Base.step,← Nat.cast_mul,Int.gcd_mul_lcm,Nat.cast_mul]
    simp
  rw [Base.modulus,Nat.cast_mul,← mul_assoc,hh,sq]
  exact mul_le_mul (mul_le_mul h₁.boxed.dyad.1 h₁.large hr.le (abs_nonneg _))
    h₁.bottom (by positivity) (by positivity)

theorem side_count (hi : ∀ X ∈ P, Hit a K J b₁ X) :
    (P.card:ℝ) ≤ 340*(2*K)*((2*K*J/R)*b₁.s/b₁.modulus) := by
  obtain ⟨hk,_,hl,hr,hj⟩ := hs.toScales.positive
  obtain ⟨hm,he⟩ := Range.modulus_pos hs h₁
  have hf : IsUnit (a:ZMod b₁.s) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime];exact h₁.aUnit
  have hK : 1 ≤ 2*K := by linarith [hs.const]
  have hJ := hs.aspect.trans (div_le_div_of_nonneg_right
    (le_mul_of_one_le_left hj.le hK) hr.le)
  refine mixed_count (-hf.unit) hs.ready hs.primes h₁.sLarge hm he rfl h₁.top h₁.regular hK hJ
    ⟨?_,?_,?_⟩ ?_
  · intro i hi' j hj'
    refine ⟨(hi _ hi').same_t (hi _ hj'),?_⟩
    linarith only [(abs_le.mp (hi _ hi').t).2,(abs_le.mp (hi _ hj').t).1]
  · intro i hi' j hj'
    exact (hi _ hi').same_v (hi _ hj') h₁
  · intro i hi' j hj'
    exact (hi _ hi').width (hi _ hj') h₁ hr
  · intro i hi'
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hi _ hi').inverse
    rw [Int.cast_add,Int.cast_mul] at h
    exact eq_neg_of_add_eq_zero_right h

end
end
end Collisions.Second
