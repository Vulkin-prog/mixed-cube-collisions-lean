module

public import MixedCube.ModulusGates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # The Bézout interval and both n ranges -/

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

namespace seen
variable (h₁ : seen w G R θ.d π₁) (h₀ : Band w G R J) (h₃ : Present w G R θ)
include h₁ h₀ h₃


omit h₁ in
theorem left_normal (ha : A ≠ 0) (hh : size A ≤ w.L^2) :
    Normal w ((θ.c:ℤ) • A) 0 :=
  Normal.justLeft (smul_ne_zero h₃.cne ha)
    ((size_times (h₃.csmall h₀) hh).trans (w.lmono (by decide)))

theorem u_gate : Cuts w (held θ π₁) (fun x X =>
    1 ≤ (readout π₁ θ.d (θ.Z₀ x) X).u ∧
    (readout π₁ θ.d (θ.Z₀ x) X).u ≤ (readout π₁ θ.d (θ.Z₀ x) X).t) 2 := by
  let v (x X) := readout π₁ θ.d (θ.Z₀ x) X
  obtain ⟨hl,hr⟩ := h₁.small_coeff h₀
  have ha := left_normal h₀ h₃ h₁.cofactors.1 (hr.trans (by linarith [sq_nonneg w.L]))
  have hb := left_normal h₀ h₃ h₁.cofactors.2
    ((size_diff _ _).trans (by linarith))
  have he (x X : Point) (A : Point) :
      dot ((θ.c:ℤ) • A) x + dot (0:Point) X = dot A (θ.Z₀ x) := by
    simp [dot,Packet.Z₀];ring
  have hh : Cuts w (held θ π₁) (fun x X => 0 < (v x X).u) 1 := by
    refine ha.positive h₁.den ?_
    intro x X hx
    rw [he,cofactor_det];exact (Integral.reads hx).u
  have hk : Cuts w (held θ π₁) (fun x X => (v x X).u-(v x X).t ≤ 0) 1 := by
    refine hb.nonpositive h₁.den ?_
    intro x X hx
    have ht := Integral.reads hx
    rw [he,show dot (cofactor π₁-π₁.coeff) (θ.Z₀ x) =
        dot (cofactor π₁) (θ.Z₀ x)-dot π₁.coeff (θ.Z₀ x) by simp [dot];ring,
      cofactor_det,coeff_cross,ht.u,ht.t,mul_sub]
  exact (hh.both hk).congr fun x X _ => by dsimp only [v];omega

theorem n_gate (hp : v₁.p ∈ w.pool) (hr : v₁.r ≠ 0 ∧ |(v₁.r:ℝ)| ≤ w.L^2)
    (f : Values → ℤ)
    (he : ∀ x X, held θ π₁ x X → diffAt π₁ v₁ (θ.Z₀ x) X =
      θ.d*v₁.r*f (readout π₁ θ.d (θ.Z₀ x) X)) :
    Cuts w (held θ π₁) (fun x X => f (readout π₁ θ.d (θ.Z₀ x) X) ∈ dyad w.N) 2 := by
  have hh : Normal w (-(θ.c:ℤ) • π₁.coeff) (v₁.p • π₁.coeff) := by
    refine ⟨Or.inr (smul_ne_zero (Stage.pool_pos hp).ne' h₁.nonzero.1),
      (size_times ?_ (h₁.coeff_size h₀)).trans (w.lmono (by decide)),
      size_times (pool_smaller hp) (h₁.coeff_size h₀)⟩
    rw [Int.cast_neg,abs_neg];exact h₃.csmall h₀
  refine hh.dyad_signed w.np w.n_global (mul_ne_zero h₁.dne hr.1) ?_ ?_
  · rw [Int.cast_mul,abs_mul]
    exact (mul_le_mul (h₁.minor_small h₀).1 hr.2 (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  intro x X hx
  exact (diffAt_linear _ _ _ _ _).symm.trans (he x X hx)

end seen

end
end
end Collisions.Bilinear
