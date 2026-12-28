module

public import MixedCube.PacketNormals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # Two dyadic moduli as four bounded half-spaces -/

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


def held (θ : Packet) (p : Pattern) (x X : Point) := Integral p θ.d (θ.Z₀ x) X

theorem Present.csmall (h₃ : Present w G R θ) (h₀ : Band w G R J) :
    |((θ.c:ℤ):ℝ)| ≤ w.L^2 := by rw [Int.cast_natCast,Nat.abs_cast];exact h₃.short h₀
theorem Present.cne (h₃ : Present w G R θ) : (θ.c:ℤ) ≠ 0 :=
  Int.natCast_ne_zero.mpr h₃.cp.ne'

theorem Normal.justLeft (hn : A ≠ 0) (hh : size A ≤ w.L^6) : Normal w A 0 :=
  ⟨Or.inl hn,hh,by simp [size];positivity⟩
theorem Normal.justRight (hn : B ≠ 0) (hh : size B ≤ w.L^4) : Normal w 0 B :=
  ⟨Or.inr hn,by simp [size];positivity,hh⟩

namespace seen
variable (h₁ : seen w G R θ.d π₁) (h₀ : Band w G R J) (h₃ : Present w G R θ)
include h₁ h₀

theorem q_gate : Cuts w (held θ π₁) (fun x X =>
    π₁.g*(readout π₁ θ.d (θ.Z₀ x) X).s ∈ dyad w.Q) 2 := by
  have ha := Normal.justRight (w := w) (smul_ne_zero h₁.gp.ne' h₁.nonzero.1)
    (size_times (h₁.gsmall h₀) (h₁.coeff_size h₀))
  refine ha.dyad_signed w.qp w.q_high h₁.dne
    ((h₁.minor_small h₀).1.trans (w.lmono (by decide))) ?_
  intro x X hx
  have hh := Integral.reads hx
  rw [scale_dot,coeff_cross,hh.s,show dot (0:Point) x = 0 by simp [dot]];ring

include h₃

theorem q'_gate : Cuts w (held θ π₁) (fun x X =>
    π₁.g*(readout π₁ θ.d (θ.Z₀ x) X).t ∈ dyad w.Q) 2 := by
  have ha : size ((θ.c:ℤ) • (π₁.g • π₁.coeff)) ≤ w.L^6 := by
    rw [size_mul]
    exact (mul_le_mul (h₃.csmall h₀) (size_times (h₁.gsmall h₀) (h₁.coeff_size h₀))
      (size_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have he := Normal.justLeft (w := w)
    (smul_ne_zero h₃.cne (smul_ne_zero h₁.gp.ne' h₁.nonzero.1)) ha
  refine he.dyad_signed w.qp w.q_high h₁.den (h₁.minor_small h₀).2 ?_
  intro x X hx
  have hh := (Integral.reads hx).t
  have ht : dot ((θ.c:ℤ) • (π₁.g • π₁.coeff)) x = π₁.g*π₁.cross (θ.Z₀ x) := by
    simp [Pattern.coeff,Pattern.cross,dot,Packet.Z₀];ring
  rw [ht,hh,show dot (0:Point) X = 0 by simp [dot]];ring

end seen

end
end
end Collisions.Bilinear
