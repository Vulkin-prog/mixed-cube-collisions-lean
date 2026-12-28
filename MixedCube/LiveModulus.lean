module

public import MixedCube.LiveEncoding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # The modulus and size conditions of the second count -/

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


theorem mod_upper (h₀ : Band w G R J) :
    ((encode w z₃).data.modulus:ℝ) ≤ w.L^12 := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have he : ((encode w z₃).data.step:ℝ) ≤ 2*R*(2*R) := by
    have hh := Nat.lcm_le_mul (Int.natAbs_pos.mpr h₁.fst.rn) (Int.natAbs_pos.mpr h₁.snd.rn)
    refine (Nat.cast_le.mpr hh).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul (by simpa [Pattern.ratios,pairTag,Row.arm] using h₁.dyadic.2.1 : (z₃.1.r.natAbs:ℝ) ≤ 2*R)
      (by simpa [Pattern.ratios,pairTag,Row.arm] using h₁.dyadic.2.2 : (z₃.2.r.natAbs:ℝ) ≤ 2*R) (by positivity) (by positivity)
  have ht : ((encode w z₃).data.three.natAbs:ℝ) ≤ 64*w.L*(64*w.L)*(64*w.L) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Second.Base.three,Int.cast_mul,
      Int.cast_mul,abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul (Stage.pool_le h₁.fst.l) (Stage.pool_le h₁.fst.p)
      (abs_nonneg _) (by positivity)) (Stage.pool_le h₁.snd.p) (abs_nonneg _) (by positivity)
  rw [Second.Base.modulus,Nat.cast_mul]
  refine (mul_le_mul he ht (by positivity) (by positivity)).trans ?_
  calc
    _ ≤ 2*w.L^2*(2*w.L^2)*(64*w.L*(64*w.L)*(64*w.L)) := by gcongr <;> exact h₀.r_small
    _ = 1048576*w.L^7 := by ring
    _ ≤ w.L^5*w.L^7 := mul_le_mul_of_nonneg_right
      ((by linarith [w.large,w.xl] : 1048576 ≤ w.L).trans
        (le_self_pow₀ w.lone (by decide))) (by positivity)
    _ = _ := by ring

theorem range (h₀ : Band w G R J) :
    Second.Range w.Y w.x G w.L R J (w.Y*w.T/G) w.a (encode w z₃).data := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hp : (encode w z₃).data.pattern 0 = {pairTag w z₃ with g := 0} := rfl
  have hb := h₁.boxed h₀
  have ha : IsCoprime z₃.1.l z₃.2.p := h₁.l_eq ▸ h₁.snd.pl.symm
  refine ⟨?_,?_,?_,?_,h₁.right_large,h₁.different,?_,h₁.common_gap,h₁.dne,
    h₁.d_size h₀,h₁.fst.pl.symm,ha.mul_left h₁.primes,h₁.mod_unit,h₁.mod_upper h₀,h₁.mod_lower⟩
  · rw [h₁.s_real];exact h₀.J_large h₁.left h₁.fst.q h₁.fst.sp
  · rw [h₁.s_real]
    refine (le_abs_self _).trans (((h₀.bounds h₁.left h₁.fst.q h₁.fst.sp).2).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith [w.large] : 2 ≤ w.x)
      (div_nonneg w.qp.le hG.le)
  · rw [h₁.s_cast];exact h₁.fst.sa
  · rw [hp]
    exact {hb with divisor := by simp;positivity}
  exact h₁.difference.trans ((mul_le_mul w.xy w.ly w.lp.le w.yp.le).trans
    ((sq w.Y).symm.le.trans (w.ymono (by decide))))

end Live

end
end
end Collisions.Bilinear
