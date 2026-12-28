module

public import MixedCube.LongDivisor
public import MixedCube.SharpSaving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # The common period counts the minor only once -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column Determinant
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

variable {i₁ i₂ : Code} {z₆ z₇ z₈ : Four} {D₅ D₆ D₇ : Finset Four} {e₀ c₀ : ℕ}

variable {v₄ v₅ v₆ : Values} {b₃ b₄ : Bool} {η₁ η₂ η₃ : Bool × Bool}
    {π₄ π₅ : Pattern × Pattern} {I₄ I₅ : Finset (Pattern × Pattern)} {z₉ z₁₀ : Point × Point}

variable {θ θ₁ θ₂ : Packet} {σ₀ σ₁ : (Bool × Bool) × (Bool × Bool)} {x y : Point}
    {B₁ B₂ : Finset (Point × Point)}

variable {φ φ₁ φ₂ : (ℕ × ℕ) × (ℕ × ℕ)} {f₁ f₂ : ℕ × ℕ}
    {d₁ d₂ d₃ d₄ : ℕ}

variable {M₀ : ℕ} {S₀ T₀ : Point → Point → Prop} {W₀ : Point → Point → ℂ}
  {α β : Point} {a₁ a₂ a₃ a₄ : ℤ}


def kernel (p : Pattern) := p.g*p.ell^2*p.left.r*p.right.r*p.left.p*p.right.p
def stretch (p : Pattern) (f : ℕ × ℕ) := kernel p*f.1*f.2

def period (θ : Packet) (φ : (ℕ × ℕ) × (ℕ × ℕ)) :=
  (θ.d * stretch θ.tags.1 φ.1 * stretch θ.tags.2 φ.2).natAbs

def PeriodFor (m : ℕ) (p : Pattern) (d : ℤ) (f : ℕ × ℕ) :=
  d*stretch p f ∣ (m:ℤ)

theorem period_both (θ : Packet) (φ : (ℕ × ℕ) × (ℕ × ℕ)) :
    PeriodFor (period θ φ) θ.tags.1 θ.d φ.1 ∧ PeriodFor (period θ φ) θ.tags.2 θ.d φ.2 := by
  simp only [PeriodFor,period,Int.natCast_natAbs,dvd_abs]
  exact ⟨dvd_mul_right ..,by rw [mul_right_comm];exact dvd_mul_right ..⟩

theorem seen.kernel_nonzero (h₁ : seen w G R d π₁) : kernel π₁ ≠ 0 := by
  obtain ⟨z,hz,_,rfl⟩ := h₁
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero hz.fst.gp.ne' (pow_ne_zero 2 hz.fst.lp.ne'))
    hz.fst.rn) hz.snd.rn) hz.fst.pp.ne') hz.snd.pp.ne'

theorem seen.stretch_nonzero (h₁ : seen w G R d π₁) (hf : f₁.1 ∈ ds w.a ∧ f₁.2 ∈ ds w.a) :
    stretch π₁ f₁ ≠ 0 :=
  mul_ne_zero (mul_ne_zero h₁.kernel_nonzero (Int.natCast_ne_zero.mpr (ds_pos hf.1).ne'))
    (Int.natCast_ne_zero.mpr (ds_pos hf.2).ne')

theorem Present.period_pos (h₃ : Present w G R θ) (hf : φ ∈ ds₄ w.a) :
    0 < period θ φ := Int.natAbs_pos.mpr
  (mul_ne_zero (mul_ne_zero h₃.dne (h₃.left.stretch_nonzero (mem_ds₄.mp hf).1))
    (h₃.right.stretch_nonzero (mem_ds₄.mp hf).2))

theorem seen.kernel_bound (h₁ : seen w G R d π₁) (h₀ : Band w G R J) :
    |(kernel π₁:ℝ)| ≤ w.x^7*G*w.L^4*R^2 := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  obtain ⟨z,hz,rfl,rfl⟩ := h₁
  have he := hz.boxed h₀
  have hr : 2*R ≤ w.x*R := mul_le_mul_of_nonneg_right (by linarith [w.large]) hR.le
  unfold kernel
  simp only [Int.cast_mul,Int.cast_pow,abs_mul,abs_pow]
  refine le_trans ?_ (show w.x*G*(w.x*w.L)^2*(w.x*R)*(w.x*R)*(w.x*w.L)*(w.x*w.L) =
    w.x^7*G*w.L^4*R^2 by ring).le
  gcongr
  · exact he.divisor
  · exact he.middle
  · exact hz.dyadic.2.1.trans hr
  · exact hz.dyadic.2.2.trans hr
  · exact (Stage.pool_le hz.fst.p).trans
      (mul_le_mul_of_nonneg_right (by linarith [w.large]) w.lp.le)
  exact (Stage.pool_le hz.snd.p).trans
    (mul_le_mul_of_nonneg_right (by linarith [w.large]) w.lp.le)

end
end
end Collisions.Bilinear
