module

public import MixedCube.PacketFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Bijection at fixed data and primitive first column -/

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

variable {v₄ v₅ v₆ : Values} {b₃ b₄ : Bool} {η₁ η₂ η₃ : Bool × Bool}
    {π₄ π₅ : Pattern × Pattern} {I₄ I₅ : Finset (Pattern × Pattern)} {z₉ z₁₀ : Point × Point}

variable {θ θ₁ θ₂ : Packet} {σ₀ σ₁ : (Bool × Bool) × (Bool × Bool)} {x y : Point}
    {B₁ B₂ : Finset (Point × Point)}


namespace Packet.Solution
variable (h₃ : Present w G R θ) (h₄ : Solution w θ x X)
include h₃ h₄

theorem fixed : Fixed w G R θ (θ.restoreFour (x,X)) := by
  have ha := h₄.left
  have hb := h₄.right
  have hc : Columns.content (θ.Z₀ x) = θ.c := h₃.content_prim.mp h₄.prim
  refine ⟨mem_admitted.mpr ⟨ha.live h₃.left,?_⟩,mem_admitted.mpr ⟨hb.live h₃.right,?_⟩,
    rfl,(ha.col_eq h₃.left).trans (hb.col_eq h₃.right).symm,
    ha.minor_eq h₃.left,hb.minor_eq h₃.right,?_,ha.side_eq h₃.left,hb.side_eq h₃.right,
    ha.tag_eq h₃.left,hb.tag_eq h₃.right,h₃.distinct⟩
  · simp only [height,restoreFour,ha.col_eq h₃.left,hc,ha.minor_eq h₃.left]
    exact h₃.content
  · simp only [height,restoreFour,hb.col_eq h₃.right,hc,hb.minor_eq h₃.right]
    exact h₃.content
  simp only [height,restoreFour,ha.col_eq h₃.left,hc]

theorem injective (hv : Solution w θ y A)
    (he : θ.restoreFour (x,X) = θ.restoreFour (y,A)) : (x,X) = (y,A) := by
  have hc := (h₄.left.code_eq h₃.left).symm.trans
    ((congrArg (fun z : Four => code w z.1) he).trans (hv.left.code_eq h₃.left))
  have hz := (Code.mk.inj hc).2.1
  have hn : (θ.c:ℤ) ≠ 0 := by have := h₃.cp;positivity
  exact Prod.ext (Prod.ext (mul_left_cancel₀ hn (congrArg Prod.fst hz))
    (mul_left_cancel₀ hn (congrArg Prod.snd hz))) (Code.mk.inj hc).1

end Packet.Solution

theorem band_le (h : Row.band w b) : |(b:ℝ)| ≤ w.Y^2 := by
  rw [abs_of_pos ((div_pos (mul_pos w.lp w.mp) (by norm_num : (0:ℝ)<4)).trans_le h.1)]
  refine h.2.trans ((mul_le_mul_of_nonneg_left w.m_high
    (by have := w.lp;positivity : 0 ≤ 512*w.L)).trans ?_)
  have ha := mul_le_mul_of_nonneg_right (by linarith [w.reserve.large] : 512 ≤ w.L)
    (sq_nonneg w.L)
  have he : 512*w.L^2 ≤ w.Y := ha.trans ((by ring : w.L*w.L^2 = w.L^3).le.trans
    (w.yl (by decide)))
  linarith [mul_le_mul_of_nonneg_right he w.yp.le]

theorem Windows.small (h : Windows w π₁ η₁ (θ.Z₀ x) X v₄) (hc : 0 < θ.c) :
    (x,X) ∈ square (w.Y^2) ×ˢ square (w.Y^2) := by
  have hh (i : ℤ) (hi : Row.band w ((θ.c:ℤ)*i)) : |(i:ℝ)| ≤ w.Y^2 := by
    have hu := band_le hi
    rw [Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast] at hu
    exact (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hc)).trans hu
  exact mem_product.mpr ⟨mem_square.mpr ⟨hh _ h.b,hh _ h.b'⟩,
    mem_square.mpr ⟨w.dyad_le w.m_high h.m,w.dyad_le w.m_high h.m'⟩⟩

end
end
end Collisions.Bilinear
