module

public import MixedCube.GateLevels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # Signed denominators and oriented exclusions -/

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


theorem scale_dot (g : ℤ) (A x : Point) : dot (g • A) x = g*dot A x := by
  simp [dot];ring

theorem flip_dot (A x : Point) : dot (-A) x = -dot A x := by simp [dot];ring

theorem sign_identity (hd : d ≠ 0) : 0 < (d.natAbs:ℤ) :=
  Int.natCast_pos.mpr (Int.natAbs_pos.mpr hd)

theorem Normal.dyad_signed (h : Normal w A B) {v : Point → Point → ℤ}
    (hp : 0 < H) (hl : H ≤ w.L*w.Y) (hd : d ≠ 0) (hh : |(d:ℝ)| ≤ w.L^4)
    (he : ∀ x X, S₀ x X → dot A x + dot B X = d*v x X) :
    Cuts w S₀ (fun x X => v x X ∈ dyad H) 2 := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  refine (h.scale (Int.abs_sign_of_ne_zero hd)).dyadic hp (sign_identity hd) ?_ ?_
  · rw [Int.cast_natCast]
    have ha : 2*w.L^5 ≤ w.Y := by
      refine le_trans ?_ (w.yl (by decide : 6 ≤ 4800))
      linarith [mul_le_mul_of_nonneg_right (by linarith [w.reserve.large] : 2 ≤ w.L)
        (by positivity : 0 ≤ w.L^5)]
    have hb : (d.natAbs:ℝ) ≤ w.L^4 := by simpa using hh
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2))
      hb (by positivity) (by positivity)).trans ?_
    have ht := mul_le_mul_of_nonneg_right ha w.yp.le
    linarith [w.ymono (by decide : 2 ≤ 3)]
  intro x X hx
  rw [scale_dot,scale_dot,← mul_add,he x X hx,← mul_assoc,Int.sign_mul_self,mul_comm]

theorem Normal.positive (h : Normal w A B) {v : Point → Point → ℤ}
    (hd : d ≠ 0) (he : ∀ x X, S₀ x X → dot A x + dot B X = d*v x X) :
    Cuts w S₀ (fun x X => 0 < v x X) 1 := by
  have hh := h.scale (Int.abs_sign_of_ne_zero hd)
  refine Cuts.atom (hh.lower (H := 0) (by have := w.yp;rw [abs_zero];positivity)) ?_
  intro x X hx
  rw [lower_iff,Int.cast_pos,scale_dot,scale_dot,← mul_add,he x X hx,← mul_assoc,
    Int.sign_mul_self,mul_pos_iff_of_pos_left (sign_identity hd)]

theorem Normal.nonpositive (h : Normal w A B) {v : Point → Point → ℤ}
    (hd : d ≠ 0) (he : ∀ x X, S₀ x X → dot A x + dot B X = d*v x X) :
    Cuts w S₀ (fun x X => v x X ≤ 0) 1 := by
  have hh := h.scale (Int.abs_sign_of_ne_zero hd)
  refine Cuts.atom (hh.upper (H := 0) (by have := w.yp;rw [abs_zero];positivity)) ?_
  intro x X hx
  rw [upper_iff,Int.cast_nonpos,scale_dot,scale_dot,← mul_add,he x X hx,← mul_assoc,
    Int.sign_mul_self,← not_lt, mul_pos_iff_of_pos_left (sign_identity hd),not_lt]

theorem Normal.exclusion (h : Normal w A B) (b : Bool) {v u : Point → Point → ℤ}
    (he : ∀ x X, S₀ x X → dot A x + dot B X = v x X-u x X) :
    Cuts w S₀ (fun x X => orient b (v x X) (u x X)) 1 := by
  cases b
  · refine (h.neg.zero_lt (v := fun x X => u x X-v x X) (S₀ := S₀) ?_).congr ?_
    · intro x X hx
      rw [flip_dot,flip_dot,← neg_add,he x X hx,neg_sub]
    intro x X _
    simp [orient]
  exact (h.zero_lt (v := fun x X => v x X-u x X) he).congr fun x X _ => by simp [orient]

end
end
end Collisions.Bilinear
