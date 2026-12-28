module

public import MixedCube.SignedGate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # Size and nonvanishing of the normals for a single pattern -/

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


theorem pool_smaller (hp : p ∈ w.pool) : |(p:ℝ)| ≤ w.L^2 := by
  refine (Stage.pool_le hp).trans ?_
  rw [sq];exact mul_le_mul_of_nonneg_right (by linarith [w.reserve.large]) w.lp.le

theorem size_diff (A B : Point) : size (A-B) ≤ size A + size B := by
  simp only [size,Prod.fst_sub,Prod.snd_sub,Int.cast_sub]
  exact max_le ((abs_sub ..).trans (add_le_add (le_max_left ..) (le_max_left ..)))
    ((abs_sub ..).trans (add_le_add (le_max_right ..) (le_max_right ..)))

theorem size_times (h : |(g:ℝ)| ≤ L^2) (ha : size A ≤ L^2) :
    size (g • A) ≤ L^4 := by
  rw [size_mul]
  exact (mul_le_mul h ha (size_nonneg _) (sq_nonneg _)).trans_eq (by ring)

namespace seen
variable (h₁ : seen w G R d π₁)
include h₁

theorem gsmall (h₀ : Band w G R J) : |(π₁.g:ℝ)| ≤ w.L^2 := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  refine (h₁.boxed h₀).divisor.trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left h₀.g_bound w.xp.le) ?_
  have hq : w.x^6*w.P ≤ w.L :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ w.base (by decide : 2 ≠ 0))
      (show 0 ≤ w.x^6 by positivity)).trans
        (by simpa using w.margin (by decide : 6 ≤ 100000) (by decide : 0 ≤ 23))
  linarith [mul_le_mul hq w.al w.ap.le w.lp.le]

theorem minor_small (h₀ : Band w G R J) :
    |(d:ℝ)| ≤ w.L^2 ∧ |(π₁.minor:ℝ)| ≤ w.L^4 := by
  obtain ⟨z,hz,rfl,rfl⟩ := h₁
  refine ⟨hz.minor_short h₀,?_⟩
  rw [hz.minor_eq.2,Int.cast_mul,abs_mul]
  exact (mul_le_mul (pool_smaller hz.fst.l) (hz.minor_short h₀) (abs_nonneg _)
    (sq_nonneg _)).trans_eq (by ring)

theorem rsmall (h₀ : Band w G R J) :
    (π₁.left.r ≠ 0 ∧ |(π₁.left.r:ℝ)| ≤ w.L^2) ∧
    (π₁.right.r ≠ 0 ∧ |(π₁.right.r:ℝ)| ≤ w.L^2) := by
  obtain ⟨z,hz,rfl,rfl⟩ := h₁
  exact ⟨⟨hz.fst.rn,(arm_rows h₀ hz.left).1.trans (by linarith [sq_nonneg w.L])⟩,
    ⟨hz.snd.rn,(arm_rows h₀ hz.right).1.trans (by linarith [sq_nonneg w.L])⟩⟩

theorem cofactors : cofactor π₁ ≠ 0 ∧ cofactor π₁ - π₁.coeff ≠ 0 := by
  have he : det (cofactor π₁) π₁.coeff = -π₁.minor := by
    simp [det,cofactor,Pattern.coeff,Pattern.minor]
  have hh : det (cofactor π₁) π₁.coeff ≠ 0 :=
    he.trans_ne (neg_ne_zero.mpr h₁.den)
  exact ⟨fun h => hh (by simp [h,det]),
    fun h => hh (by rw [sub_eq_zero.mp h];simp [det,mul_comm])⟩

theorem coeff_size (h₀ : Band w G R J) : size π₁.coeff ≤ w.L^2 :=
  (h₁.small_coeff h₀).1.trans (by linarith [sq_nonneg w.L])

end seen

end
end
end Collisions.Bilinear
