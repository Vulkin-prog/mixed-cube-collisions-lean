module

public import MixedCube.PacketTube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # Area and volume bounds for the determinant estimate -/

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


theorem envelope (h₀ : Band w G R J) :
    |(θ.target w:ℝ)|+outerSize w θ*(2*(4*w.M)) ≤
      w.x^6*w.L*w.M^2/θ.c := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hc : 0 < (θ.c:ℝ) := Nat.cast_pos.mpr h₃.cp
  have hc' : 1 ≤ (θ.c:ℝ) := by exact_mod_cast h₃.cp
  refine (add_le_add (h₃.target_bound h₀) le_rfl).trans ?_
  unfold outerSize
  field_simp
  have ha := w.mono (by decide : 1 ≤ 5)
  rw [pow_one] at ha
  have hb := mul_le_mul_of_nonneg_right (by linarith [w.large] : 2 ≤ w.x)
    (by positivity : 0 ≤ w.x^5)
  linarith [w.large]

theorem volume_ok (h₀ : Band w G R J) :
    |(θ.target w:ℝ)|+outerSize w θ*(4*w.M) ≤ w.L^2*innerSize w θ^2 := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hc : 0 < (θ.c:ℝ) := Nat.cast_pos.mpr h₃.cp
  have hc' : 1 ≤ (θ.c:ℝ) := by exact_mod_cast h₃.cp
  have hh : 0 < outerSize w θ := by rw [h₃.outer_eq];have := h₃.radius_pos;positivity
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
    (by positivity) (by norm_num : (1:ℝ) ≤ 2)) hh.le)).trans
    ((h₃.envelope h₀).trans ?_)
  have he : 64*w.x^6 ≤ w.L := by
    refine le_trans ?_ (w.power 7 (by decide))
    rw [pow_succ' w.x 6]
    exact mul_le_mul_of_nonneg_right (by linarith [w.large]) (by positivity)
  unfold innerSize
  field_simp
  linarith [mul_le_mul he (h₃.short h₀) hc.le w.lp.le]

theorem room (h₀ : Band w G R J) (h₂ : Encloses w θ Γ) :
    Room (h₃.tube h₂) (w.L^4802) := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hc : 0 < (θ.c:ℝ) := Nat.cast_pos.mpr h₃.cp
  have hc' : 1 ≤ (θ.c:ℝ) := by exact_mod_cast h₃.cp
  refine ⟨h₃.upper_radius,?_,(h₃.envelope h₀).trans ?_⟩
  · change 2*(4*w.M) ≤ _
    exact le_trans (by linarith [w.M_upper] : 2*(4*w.M) ≤ w.L^4801)
      (w.lmono (by decide))
  change _ ≤ w.L^4802 * innerSize w θ
  have hh : 8*w.x^6 ≤ w.L := by
    refine le_trans ?_ (w.power 7 (by decide))
    rw [pow_succ' w.x 6]
    exact mul_le_mul_of_nonneg_right (by linarith [w.large]) (by positivity)
  unfold innerSize
  field_simp
  have ht := mul_le_mul hh (show w.M ≤ w.L^4801 by linarith [w.M_upper]) w.mp.le w.lp.le
  rw [← pow_succ',show (4801:ℕ)+1 = 4802 from rfl] at ht
  linarith

theorem smooth (h₀ : Band w G R J) (h₂ : Encloses w θ Γ) :
    Smooth (h₃.tube h₂) w.L := by
  exact ⟨w.reserve.large,h₃.lower_radius h₀,h₃.upper_radius,
    (by change 4*w.M ≤ _;linarith [w.mp,w.M_upper]),h₃.width_ok h₀,h₃.volume_ok h₀,
    (w.ceil_bounds 4782).1,(w.ceil_bounds 4778).1,rfl,by
      change ((6000:ℕ):ℝ)*stride w ≤ 4*w.M
      push_cast;linarith [w.stride_bound,w.mp],
    fun b hb => (h₂.limited.good b hb).1.2.1,fun b hb => (h₂.limited.good b hb).1.2.2⟩

end Present

end
end
end Collisions.Bilinear
