module

public import MixedCube.TubeVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # Boundary cost for the actual gate normals -/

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


theorem envelope_size (h₀ : Band w G R J) :
    |(θ.target w:ℝ)| ≤ w.Y^4 := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hc : 0 < (θ.c:ℝ) := Nat.cast_pos.mpr h₃.cp
  have hc' : 1 ≤ (θ.c:ℝ) := by exact_mod_cast h₃.cp
  refine (h₃.target_bound h₀).trans ((div_le_self (by positivity) hc').trans ?_)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (w.power 5 (by decide)) w.lp.le)
    (pow_le_pow_left₀ w.mp.le w.m_high 2) (sq_nonneg _) (by positivity)).trans ?_
  have hi := mul_le_mul_of_nonneg_right (w.yl (by decide : 4 ≤ 4800)) (sq_nonneg w.Y)
  linarith [w.ymono (by decide : 3 ≤ 4)]

theorem drift (h₂ : Encloses w θ Γ) (h : gate₀ ∈ Γ) :
    gate₀.movement (h₃.tube h₂)+(levels w:ℝ) ≤ w.x^10*w.L^4782 := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hh := (h₂.limited.good _ h).1.2.2
  have he : outerSize w θ/innerSize w θ = 8192 := by
    rw [h₃.outer_eq,mul_div_cancel_right₀ _ h₃.radius_pos.ne']
  change (|(gate₀.right.1:ℝ)|+|(gate₀.right.2:ℝ)| * (outerSize w θ/innerSize w θ))*
    (((6000:ℕ):ℝ)*stride w) + (levels w:ℝ) ≤ _
  rw [he,levels,stride]
  push_cast
  have hh' : 98316002 ≤ w.x^10 := by
    linarith [w.large,le_self_pow₀ w.xone (by decide : 10 ≠ 0)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh' (by positivity))
  refine le_trans (add_le_add (mul_le_mul (add_le_add ((size_fst _).trans hh)
    (mul_le_mul_of_nonneg_right ((size_snd _).trans hh) (by norm_num : (0:ℝ) ≤ 8192)))
    (mul_le_mul_of_nonneg_left (w.ceil_bounds 4778).2 (by norm_num : (0:ℝ) ≤ 6000))
    (by positivity) (by positivity)) (w.ceil_bounds 4782).2) ?_
  exact le_of_eq (by ring)

theorem boundary (h₀ : Band w G R J) (h₂ : Encloses w θ Γ) :
    Boundary (h₃.tube h₂) w.Y (w.L^4802) (w.x^10*w.L^4782) := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hr : w.L^4802 ≤ w.Y^2 := by
    rw [w.reserve.scale,← pow_mul];exact w.lmono (by decide)
  refine ⟨w.reserve.ytwo,h₃.room h₀ h₂,hr,h₃.D_ne,h₃.envelope_size h₀,
    ?_,one_le_mul_of_one_le_of_one_le (one_le_pow₀ w.xone) (one_le_pow₀ w.lone),
    fun _ h => h₃.drift h₂ h⟩
  intro b hb
  obtain ⟨hm,ha,hb'⟩ := (h₂.limited.good b hb).1
  exact ⟨hm,ha.trans ((w.lmono (by decide)).trans hr),hb'.trans ((w.lmono (by decide)).trans hr)⟩

end Present

end
end
end Collisions.Bilinear
