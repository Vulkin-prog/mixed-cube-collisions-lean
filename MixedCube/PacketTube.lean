module

public import MixedCube.WallControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # The enclosing tube at its content-dependent scale -/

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


theorem radius_pos : 0 < innerSize w θ := by
  have hc : 0 < (θ.c:ℝ) := Nat.cast_pos.mpr h₃.cp
  unfold innerSize;exact div_pos (mul_pos w.lp w.mp) (by positivity)

theorem outer_eq : outerSize w θ = 8192*innerSize w θ := by
  have hc : 0 < (θ.c:ℝ) := Nat.cast_pos.mpr h₃.cp
  unfold innerSize outerSize;field_simp;ring

theorem upper_radius : outerSize w θ ≤ w.L^4802 := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hc : 0 < (θ.c:ℝ) := Nat.cast_pos.mpr h₃.cp
  have hc' : 1 ≤ (θ.c:ℝ) := by exact_mod_cast h₃.cp
  unfold outerSize
  refine (div_le_self (by positivity) hc').trans ?_
  have hi := mul_le_mul_of_nonneg_left w.M_upper w.lp.le
  rw [← pow_succ'] at hi
  convert hi using 1;ring

theorem lower_radius (h₀ : Band w G R J) : w.L^4798 ≤ innerSize w θ := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hc : 0 < (θ.c:ℝ) := Nat.cast_pos.mpr h₃.cp
  have hc' : 1 ≤ (θ.c:ℝ) := by exact_mod_cast h₃.cp
  rw [innerSize,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (h₃.short h₀) (by norm_num : (0:ℝ) ≤ 8)) (by positivity : 0 ≤ w.L^4798)).trans ?_
  have ht := mul_le_mul_of_nonneg_left w.M_lower w.lp.le
  rw [← mul_assoc, mul_comm _ (8:ℝ),mul_assoc,← pow_add]
  rw [mul_left_comm w.L 8,← pow_succ'] at ht
  exact ht

theorem width_ok (h₀ : Band w G R J) : 4*w.M ≤ w.L^2*innerSize w θ := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hc : 0 < (θ.c:ℝ) := Nat.cast_pos.mpr h₃.cp
  have hc' : 1 ≤ (θ.c:ℝ) := by exact_mod_cast h₃.cp
  rw [innerSize,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have he := mul_le_mul (by linarith [w.reserve.large] : 32 ≤ w.L) (h₃.short h₀) hc.le w.lp.le
  linarith [mul_le_mul_of_nonneg_right he w.mp.le]

def tube (h₂ : Encloses w θ Γ) : Tube where
  gates := Γ
  det0 := θ.target w
  inner := innerSize w θ
  outer := outerSize w θ
  width := 4*w.M
  levels := levels w
  step := stride w
  depth := 6000
  inner_pos := h₃.radius_pos
  nested := by rw [h₃.outer_eq];linarith [h₃.radius_pos]
  length := by linarith [w.mone]
  many := w.levels_pos
  stride := w.stride_pos
  confines := h₂.confines h₃

theorem target_bound (h₀ : Band w G R J) :
    |(θ.target w:ℝ)| ≤ w.x^5*w.L*w.M^2/θ.c := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hc : 0 < (θ.c:ℝ) := Nat.cast_pos.mpr h₃.cp
  rw [le_div_iff₀ hc,mul_comm,← abs_of_pos hc,← Int.cast_natCast,← abs_mul,← Int.cast_mul,
    h₃.D_mul,Int.cast_neg,abs_neg,Int.cast_mul,abs_mul]
  exact (mul_le_mul w.height (h₃.d_upper h₀) (abs_nonneg _) (by positivity)).trans_eq
    (by unfold Stage.M;ring)

end Present

end
end
end Collisions.Bilinear
