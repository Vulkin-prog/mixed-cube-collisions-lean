module

public import MixedCube.PatternGates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # Eight explicit box inequalities enclosing all matrix entries -/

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


def bPair (w : Stage) (A : Point) : Finset Gate :=
  {ceilingGate (-A) 0 (-(w.L*w.M/4)),ceilingGate A 0 (512*w.L*w.M)}
def xPair (w : Stage) (A : Point) : Finset Gate := {floorGate 0 A w.M,ceilingGate 0 A (2*w.M)}
def walls (w : Stage) (θ : Packet) :=
  (bPair w ((θ.c:ℤ),0) ∪ bPair w (0,(θ.c:ℤ))) ∪ (xPair w (1,0) ∪ xPair w (0,1))

theorem pair_bounds (w : Stage) :
    512*w.L*w.M ≤ w.Y^3 ∧ 2*w.M ≤ w.Y^3 := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have he : 512*w.L^2 ≤ w.Y := by
    refine le_trans ?_ (w.yl (by decide : 3 ≤ 4800))
    linarith [mul_le_mul_of_nonneg_right (by linarith [w.reserve.large] : 512 ≤ w.L)
      (sq_nonneg w.L)]
  have ha : 512*w.L*w.M ≤ w.Y^3 := by
    linarith [w.ymono (by decide : 2 ≤ 3),mul_le_mul_of_nonneg_right he w.yp.le,
      mul_le_mul_of_nonneg_left w.m_high w.lp.le]
  exact ⟨ha,by linarith [mul_le_mul_of_nonneg_right w.lone w.mp.le]⟩

theorem limit_bPair (h : Normal w A 0) : Limited w (bPair w A) 2 := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hh : Normal w (-A) 0 := by simpa using h.neg
  refine ⟨card_le_two,?_⟩
  intro b hb
  simp only [bPair,mem_insert,mem_singleton] at hb
  rcases hb with rfl|rfl
  · apply hh.upper
    rw [abs_neg,abs_of_pos (by positivity)]
    linarith [(pair_bounds w).1,mul_pos w.lp w.mp]
  exact h.upper (by rw [abs_of_pos (by positivity)];exact (pair_bounds w).1)

theorem limit_xPair (h : Normal w 0 A) : Limited w (xPair w A) 2 := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  refine ⟨card_le_two,?_⟩
  intro b hb
  simp only [xPair,mem_insert,mem_singleton] at hb
  rcases hb with rfl|rfl
  · exact h.lower (by rw [abs_of_pos w.mp];linarith [(pair_bounds w).2])
  exact h.upper (by rw [abs_of_pos (by positivity)];exact (pair_bounds w).2)

theorem Present.limited (h₃ : Present w G R θ) (h₀ : Band w G R J) :
    Limited w (walls w θ) 8 := by
  have hh := (h₃.csmall h₀).trans (w.lmono (by decide : 2 ≤ 6))
  have hl := one_le_pow₀ (n := 4) w.lone
  refine Limited.join (Limited.join (limit_bPair (Normal.justLeft ?_ ?_))
    (limit_bPair (Normal.justLeft ?_ ?_))) (Limited.join (limit_xPair (Normal.justRight ?_ ?_))
    (limit_xPair (Normal.justRight ?_ ?_)))
  · simp [h₃.cp.ne']
  · rw [(size_axes _).1];exact hh
  · simp [h₃.cp.ne']
  · rw [(size_axes _).2];exact hh
  · simp
  · rw [(size_axes _).1];simpa using hl
  · simp
  rw [(size_axes _).2];simpa using hl

theorem bPair_eq : accepts (bPair w A) x X ↔ Row.band w (dot A x) := by
  simp only [bPair,accepts,mem_insert,mem_singleton,or_imp,forall_and,forall_eq,upper_iff,
    flip_dot,Row.band]
  simp [dot]
theorem xPair_eq : accepts (xPair w A) x X ↔ dot A X ∈ dyad w.M := by
  simp only [xPair,accepts,mem_insert,mem_singleton,or_imp,forall_and,forall_eq,upper_iff,
    lower_iff,mem_dyad]
  simp [dot]
theorem walls_iff : accepts (walls w θ) x X ↔ wall w (θ.Z₀ x) X := by
  simp only [walls,accepts_join,bPair_eq,xPair_eq,wall]
  simp [dot,Packet.Z₀,and_assoc]

end
end
end Collisions.Bilinear
