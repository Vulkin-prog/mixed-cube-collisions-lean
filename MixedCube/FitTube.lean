module

public import MixedCube.TubeEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # All hypotheses of the determinant bound for a short divisor list -/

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

variable {v₀ : (ZMod M₀)ˣ} {τ : Residue M₀} {E₀ : Finset (Residue M₀)}

variable {Q₁ Q₂ : Quad p₀} {i i₁₀ : Fin 4} {e₁₀ : Equiv.Perm (Fin 4)}

variable {Γ Γ₁ Γ₂ : Finset Gate} {gate₀ : Gate} {F₂₀ : Tube}
  {P₁ P₂ P₃ : Point → Point → Prop} {b₅ b₆ b₇ : ℕ}

namespace Present
variable (h₃ : Present w G R θ)
include h₃


variable [Fact p₀.Prime] (h₇ : Uniform w p₀ F) (h₀ : Band w G R J)
include h₀ h₇

theorem aspect (h₂ : Encloses w θ Γ) :
    Aspect (h₃.tube h₂) w.L w.Y w.M (w.x^10) p₀ θ.c := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hc : 0 < (θ.c:ℝ) := Nat.cast_pos.mpr h₃.cp
  have hc' : 1 ≤ (θ.c:ℝ) := by exact_mod_cast h₃.cp
  have hx : 1024 ≤ w.x^10 := by
    linarith [w.large,le_self_pow₀ w.xone (by decide : 10 ≠ 0)]
  refine ⟨w.mp,?_,h₇.upper,h₃.cp,h₃.short h₀,?_,?_⟩
  · rw [Stage.M,mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right w.s_sq (sq_nonneg _)
  · change 4*w.M / innerSize w θ ≤ _
    unfold innerSize;field_simp;linarith
  change outerSize w θ ≤ _
  unfold outerSize
  gcongr

theorem feasible (h₂ : Encloses w θ Γ) (hf : shortList w φ)
    (he : firstTwo (fun i => (h₃.forms (e₁₀ i)).num)) :
    Feasible (h₃.tube h₂) (h₃.quad h₇ e₁₀) w.L w.Y w.M (w.x^10) (period θ φ) θ.c := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  refine ⟨h₃.aspect h₇ h₀ h₂,h₃.rows_ready h₇ h₀ he,h₃.smooth h₀ h₂,h₃.boundary h₀ h₂,
    ?_,?_,fun b hb => (h₂.limited.good _ hb).2,?_,?_,h₃.period_bound h₀ hf⟩
  · change Γ.card + 2 ≤ 1024
    have := h₂.limited.card;omega
  · have hh : w.M ≤ w.Y^2 :=
      w.m_high.trans ((mul_le_mul_of_nonneg_right w.ly w.yp.le).trans_eq (sq _).symm)
    exact (w.levels_bound.trans (by linarith : w.M/16 ≤ w.Y^2)).trans (w.ymono (by decide))
  · exact (w.lmono (by decide : 4798 ≤ 4799)).trans
      (w.m_ge.trans (by linarith [h₇.lower]))
  refine h₇.upper.trans ((mul_le_mul (w.power 10 (by decide)) w.m_high
    w.mp.le w.lp.le).trans ?_)
  rw [← mul_assoc,← sq,sq w.Y]
  exact mul_le_mul_of_nonneg_right (w.yl (by decide)) w.yp.le

end Present

end
end
end Collisions.Bilinear
