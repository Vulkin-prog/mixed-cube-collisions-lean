module

public import MixedCube.ThirdSquare
public import MixedCube.FixedRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Recovery from two columns and the parameter pattern -/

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

variable {i₁ i₂ : Code} {z₆ z₇ z₈ : Four} {D₅ D₆ D₇ : Finset Four} {e₀ c₀ : ℕ}


namespace Live
variable (h₁ : Live w G R z₃)
include h₁

theorem recover (h₂ : Live w G R z₄) (he : code w z₃ = code w z₄)
    (ht : pairTag w z₃ = pairTag w z₄) : z₃ = z₄ := by
  obtain ⟨hx,hz,hd⟩ := Code.mk.inj he
  have hs := h₁.col_one
  have hu := h₁.col_two
  rw [ht,hx,hd,h₂.col_one] at hs
  rw [ht,hz,h₂.col_two] at hu
  have hk : z₃.1.key = z₄.1.key := Prod.ext (congrArg Pattern.g ht)
    (Prod.ext (mul_left_cancel₀ h₂.dne hs.symm)
      (Prod.ext (mul_left_cancel₀ h₂.den hu.symm) (congrArg Pattern.ell ht)))
  exact Prod.ext (h₁.fst.recover h₂.fst hk (congrArg Pattern.left ht))
    (h₁.snd.recover h₂.snd (h₁.key.symm.trans (hk.trans h₂.key)) (congrArg Pattern.right ht))

theorem location : Location w.a (minor z₃) (Xcol z₃) (Zcol w z₃) (pairTag w z₃)
    z₃.1.s z₃.1.t (z₃.1.u w) z₃.1.n := by
  refine ⟨h₁.minor_eq.2,h₁.den,h₁.col_one,h₁.col_two,h₁.fst.st,h₁.fst.u_bounds.1,
    h₁.fst.u_bounds.2,?_,h₁.fst.line.symm,rfl,h₁.b_snd,h₁.fst.fst_dvd,h₁.fst.off⟩
  exact ⟨z₃.1.v w,by linarith [h₁.fst.bezout]⟩

theorem nonzero : (pairTag w z₃).first ≠ 0 ∧ (pairTag w z₃).last ≠ 0 := by
  constructor <;> intro he <;> apply h₁.independent <;> simp [det,he]

end Live

theorem Row.Valid.box_b (h : o.Valid w) : |(o.b w:ℝ)| ≤ w.Y^2 := by
  rw [abs_of_pos (Int.cast_pos.mpr h.bp)]
  refine h.band.2.trans ((mul_le_mul_of_nonneg_left w.m_high
    (by have := w.lp;positivity : 0 ≤ 512*w.L)).trans ?_)
  have ha := mul_le_mul_of_nonneg_right (by linarith [w.reserve.large] : 512 ≤ w.L)
    (sq_nonneg w.L)
  have he : 512*w.L^2 ≤ w.Y := ha.trans ((by ring : w.L*w.L^2 = w.L^3).le.trans
    (w.yl (by decide)))
  linarith [mul_le_mul_of_nonneg_right he w.yp.le]

theorem Live.small (h₁ : Live w G R z₃) :
    Small (w.Y^2) w.a (Xcol z₃) (Zcol w z₃) := by
  have he : w.Y^2 ≤ (w.Y^2)^2 := le_self_pow₀ (one_le_pow₀ w.yone) (by decide)
  exact ⟨by linarith [w.ly,w.reserve.large,w.yone,(le_self_pow₀ w.yone (by decide : 2 ≠ 0))],
    by rw [← pow_mul];exact w.a_le,(w.dyad_le w.m_high h₁.fst.m).trans he,
    (w.dyad_le w.m_high h₁.snd.m).trans he,h₁.fst.box_b.trans he,h₁.snd.box_b.trans he⟩

end
end
end Collisions.Bilinear
