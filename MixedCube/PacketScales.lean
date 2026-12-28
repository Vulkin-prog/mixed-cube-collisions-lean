module

public import MixedCube.PacketGates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # Integer smoothing scales with room for all translates -/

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


def levels (w : Stage) := ⌈w.L^4782⌉₊
def stride (w : Stage) := ⌈w.L^4778⌉₊

namespace Stage
variable (w : Stage)

theorem ceil_bounds (i : ℕ) :
    w.L^i ≤ (⌈w.L^i⌉₊:ℝ) ∧ (⌈w.L^i⌉₊:ℝ) ≤ 2*w.L^i := by
  refine ⟨Nat.le_ceil _,?_⟩
  have ht := Nat.ceil_lt_add_one (pow_nonneg w.lp.le i)
  linarith [one_le_pow₀ (n := i) w.lone]

theorem levels_pos : 0 < levels w :=
  Nat.ceil_pos.mpr (pow_pos w.lp _)
theorem stride_pos : 0 < stride w :=
  Nat.ceil_pos.mpr (pow_pos w.lp _)

theorem large_M : 1000000*w.L^4782 ≤ w.M := by
  refine le_trans ?_ ((w.lmono (by decide : 4783 ≤ 4799)).trans w.m_ge)
  rw [show (4783:ℕ) = 4782+1 from rfl,pow_succ' w.L 4782,mul_le_mul_iff_left₀ (pow_pos w.lp _)]
  exact w.reserve.large

theorem levels_bound : (levels w:ℝ) ≤ w.M/16 := by
  unfold levels
  linarith [(w.ceil_bounds 4782).2,w.large_M,pow_pos w.lp 4782]

theorem stride_bound : 6000*(stride w:ℝ) ≤ w.M := by
  unfold stride
  linarith [(w.ceil_bounds 4778).2,w.lmono (by decide : 4778 ≤ 4782),w.large_M,
    pow_pos w.lp 4782]

theorem S_large : 1024*w.S ≤ w.L := by
  have ht : 1024^2 ≤ w.L := by linarith [w.large,w.xl]
  exact le_of_sq_le_sq ((mul_pow _ _ 2).le.trans
    ((mul_le_mul ht w.s_sq (sq_nonneg _) w.lp.le).trans_eq (sq _).symm)) w.lp.le

theorem M_upper : 1024*w.M ≤ w.L^4801 := by
  rw [show (4801:ℕ) = 4800+1 from rfl,pow_succ,← w.reserve.scale,Stage.M]
  linarith [mul_le_mul_of_nonneg_left w.S_large w.yp.le]

theorem M_lower : 8*w.L^4799 ≤ w.M := by
  apply le_of_mul_le_mul_left _ w.xp
  refine le_trans ?_ w.m_low
  have hx : 8*w.x ≤ w.L := by
    refine le_trans ?_ (w.power 2 (by decide))
    linarith [mul_le_mul_of_nonneg_right (by linarith [w.large] : 8 ≤ w.x) w.xp.le]
  have hh := mul_le_mul_of_nonneg_right hx (pow_nonneg w.lp.le 4799)
  rw [w.reserve.scale,show (4800:ℕ) = 4799+1 from rfl,pow_succ' w.L 4799]
  linarith

end Stage

def innerSize (w : Stage) (θ : Packet) := w.L*w.M/(8*θ.c)
def outerSize (w : Stage) (θ : Packet) := 1024*w.L*w.M/θ.c

end
end
end Collisions.Bilinear
