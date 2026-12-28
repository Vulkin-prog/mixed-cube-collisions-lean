module

public import MixedCube.ShortRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Admissibility certificates for the averaged density count -/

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


namespace seen
variable (h₁ : seen w G R d π₁)
include h₁

theorem nonzero : π₁.coeff ≠ 0 ∧ π₁.first ≠ 0 ∧ π₁.last ≠ 0 := by
  obtain ⟨z,hz,_,rfl⟩ := h₁
  exact ⟨fun h => hz.snd.rn (congrArg Prod.fst h),hz.nonzero⟩

theorem small_coeff (h₀ : Band w G R J) :
    size π₁.coeff ≤ w.L^2/2 ∧ size (cofactor π₁) ≤ w.L^2/2 := by
  obtain ⟨z,hz,_,rfl⟩ := h₁
  have ha := arm_rows h₀ hz.left
  have hb := arm_rows h₀ hz.right
  simp only [size,Pattern.coeff,cofactor,Int.cast_neg,abs_neg]
  exact ⟨max_le hb.1 ha.1,max_le hb.2.1 ha.2.1⟩

theorem boxed (h₀ : Band w G R J) : Boxed w.x G w.L R J d π₁ := by
  obtain ⟨z,hz,rfl,rfl⟩ := h₁;exact hz.boxed h₀

theorem compact (h₀ : Band w G R J) : CompactRows w.Y π₁ := by
  have hh (A : Point) (hn : A ≠ 0) (hs : size A ≤ w.L^4) : CompactRow w.Y A := by
    have hu := hs.trans ((w.yl (by decide)).trans (le_self_pow₀ w.yone (by decide : 5 ≠ 0)))
    exact ⟨hn,(size_fst _).trans hu,(size_snd _).trans hu⟩
  have hc := (h₁.small_coeff h₀).1
  obtain ⟨hl,hr⟩ := h₁.short_num h₀
  obtain ⟨ha,hb,hd⟩ := h₁.nonzero
  exact ⟨hh _ ha (by linarith [w.lmono (by decide : 2 ≤ 4),sq_nonneg w.L]),
    hh _ hb hl,hh _ hd hr⟩

end seen

structure Certified (w : Stage) (θ : Packet) (m : ℕ) (E : Finset (Residue m)) : Prop where
  pos : 0 < m
  size : (m:ℝ) ≤ w.Y
  valid : ∀ x, red m x ∈ E → usefulAt θ x

theorem Present.certified (h₃ : Present w G R θ) (h₀ : Band w G R J)
    (hf : shortList w φ) [NeZero (period θ φ)] :
    Certified w θ (period θ φ) (residues θ (period θ φ)) :=
  ⟨NeZero.pos _ ,(h₃.period_bound h₀ hf).trans (w.yl (by decide)),
    fun _ hi => residues_valid hi⟩

theorem Present.eligible (h₃ : Present w G R θ) (h₀ : Band w G R J)
    (hc : Certified w θ M₀ E₀) (hx : red M₀ x ∈ E₀) :
    Visible x θ.d ∧ Eligible w.Y w.x G w.L R J θ.c θ.d x θ.tags.1 ∧
      Eligible w.Y w.x G w.L R J θ.c θ.d x θ.tags.2 := by
  obtain ⟨ha,hb,hd⟩ := hc.valid x hx
  exact ⟨ha,⟨h₃.left.boxed h₀,h₃.left.compact h₀,hb⟩,
    ⟨h₃.right.boxed h₀,h₃.right.compact h₀,hd⟩⟩

end
end
end Collisions.Bilinear
