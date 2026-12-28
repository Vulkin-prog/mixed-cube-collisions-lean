module

public import MixedCube.CoefficientGates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # Twelve linear inequalities for each pattern -/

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


def extras (w : Stage) (p : Pattern) (η : Bool × Bool) (Z X : Point) (v : Values) :=
  p.g*v.s ∈ dyad w.Q ∧ p.g*v.t ∈ dyad w.Q ∧ (1 ≤ v.u ∧ v.u ≤ v.t) ∧
  v.n.1 ∈ dyad w.N ∧ v.n.2 ∈ dyad w.N ∧
  orient η.1 (p.left.p*X.1) Z.1 ∧ orient η.2 (p.right.p*X.2) Z.2

def wall (w : Stage) (Z X : Point) :=
  Row.band w Z.1 ∧ Row.band w Z.2 ∧ X.1 ∈ dyad w.M ∧ X.2 ∈ dyad w.M

theorem windows_iff : Windows w π₁ η₁ Z X v₄ ↔ wall w Z X ∧ extras w π₁ η₁ Z X v₄ :=
  ⟨fun h => ⟨⟨h.b,h.b',h.m,h.m'⟩,h.q,h.q',⟨h.lower,h.upper⟩,h.n,h.n',h.side,h.side'⟩,
    fun ⟨⟨a,b,c,d⟩,e,f,⟨g,h⟩,i,j,k,l⟩ => ⟨c,d,a,b,e,f,g,h,i,j,k,l⟩⟩

theorem size_axes (u : ℤ) :
    size (u,0) = |(u:ℝ)| ∧ size (0,u) = |(u:ℝ)| := by
  simp [size,abs_nonneg]

theorem seen.gates (h₁ : seen w G R θ.d π₁) (h₀ : Band w G R J)
    (h₃ : Present w G R θ) (η : Bool × Bool) :
    Cuts w (held θ π₁) (fun x X => extras w π₁ η (θ.Z₀ x) X
      (readout π₁ θ.d (θ.Z₀ x) X)) 12 := by
  have hc : |(-(θ.c:ℤ):ℝ)| ≤ w.L^6 := by
    rw [abs_neg]
    exact (h₃.csmall h₀).trans (w.lmono (by decide))
  have hp := h₁.primes
  have hq (p : ℤ) (hh : p ∈ w.pool) : |(p:ℝ)| ≤ w.L^4 :=
    (pool_smaller hh).trans (w.lmono (by decide))
  have ha : Normal w (-(θ.c:ℤ),0) (π₁.left.p,0) :=
    ⟨Or.inr (fun h => (Stage.pool_pos hp.1).ne' (congrArg Prod.fst h)),
      by rw [(size_axes _).1,Int.cast_neg];exact hc,
      by rw [(size_axes _).1];exact hq _ hp.1⟩
  have hb : Normal w (0,-(θ.c:ℤ)) (0,π₁.right.p) :=
    ⟨Or.inr (fun h => (Stage.pool_pos hp.2).ne' (congrArg Prod.snd h)),
      by rw [(size_axes _).2,Int.cast_neg];exact hc,
      by rw [(size_axes _).2];exact hq _ hp.2⟩
  have hu := h₁.n_gate h₀ h₃ hp.1 (h₁.rsmall h₀).1 (fun v => v.n.1)
    (fun x X h => (Integral.reads h).n)
  have hv := h₁.n_gate h₀ h₃ hp.2 (h₁.rsmall h₀).2 (fun v => v.n.2)
    (fun x X h => (Integral.reads h).n')
  refine (h₁.q_gate h₀).both ((h₁.q'_gate h₀ h₃).both ((h₁.u_gate h₀ h₃).both
    (hu.both (hv.both ((ha.exclusion η.1 (v := fun _ X => π₁.left.p*X.1)
      (u := fun x _ => (θ.Z₀ x).1) ?_).both (hb.exclusion η.2
      (v := fun _ X => π₁.right.p*X.2) (u := fun x _ => (θ.Z₀ x).2) ?_))))))
  all_goals intro x X _;simp [Packet.Z₀,dot];ring

end
end
end Collisions.Bilinear
