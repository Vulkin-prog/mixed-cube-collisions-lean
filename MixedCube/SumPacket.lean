module

public import MixedCube.TwoPacketPrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # Joint density and cardinality bounds at fixed content -/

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

variable {allE : (Pattern × Pattern) → ℕ} {E₁ : ∀ i, Finset (Residue (allE i))} {I₆ : Finset ℤ}
    {s₁₀ s₁₁ : Finset Packet}

namespace Band
variable (h₀ : Band w G R J)
include h₀


theorem price_sum
    (hi : ∀ i ∈ I₄, Present w G R ⟨d,c₀,σ₀,i⟩)
    (hc : ∀ i ∈ I₄, Certified w ⟨d,c₀,σ₀,i⟩ (allE i) (E₁ i)) :
    ∑ i ∈ I₄, |(d:ℝ)| * w.x^1134*savings w.Y w.L w.M c₀ (E₁ i) ≤ combined w G d := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  rcases I₄.eq_empty_or_nonempty with hd|⟨j,hj⟩
  · rw [hd,sum_empty];exact h₀.combined_nn d
  have ha := hi j hj
  have ht : Retained w.Y w.x G w.L R J c₀ d I₄ E₁ := by
    refine ⟨fun i h => ⟨(hc i h).pos,(hc i h).size⟩,
      fun i h _ hx => (hi i h).eligible h₀ (hc _ h) hx⟩
  have hd : d ≠ 0 := ha.dne
  have hh : |(d:ℝ)| ≤ w.Y^20 := (ha.left.minor_small h₀).1.trans
    ((w.yl (by decide)).trans (le_self_pow₀ w.yone (by decide)))
  have he := Column.joint w.reserve.ytwo (h₀.scales w.xone) w.budget hd hh
    (ha.d_size h₀) (Int.natCast_pos.mpr ha.cp)
    (by rw [Int.cast_natCast];exact (ha.short h₀).trans (pow_le_pow_left₀ w.lp.le w.ly 2)) ht
  have hu : (I₄.card:ℝ) ≤ (78732*w.x^7*w.x*w.L^3*Column.volume G R J)^2 := by
    refine pair_square (P := Boxed w.x G w.L R J d) ?_
      (fun _ hm => Column.all_bound (h₀.scales w.xone) w.budget hd hh hm)
    exact fun i h => ⟨(hi _ h).left.boxed h₀,(hi _ h).right.boxed h₀⟩
  unfold savings
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div,← mul_sum,mul_add]
  exact add_le_add (h₀.price_one d hu) (h₀.price_two hd ha.cp he)

theorem bundle_total [Fact p₀.Prime] (h₇ : Uniform w p₀ F)
    (hi : ∀ i ∈ I₄, Present w G R ⟨d,c₀,σ₀,i⟩) :
    ∑ i ∈ I₄, ‖∑ z ∈ bundle w G R ⟨d,c₀,σ₀,i⟩, cost F z‖ ≤ combined w G d := by
  let Choices := (m : ℕ) × Finset (Residue m)
  have he (i : Pattern × Pattern) : ∃ t : Choices, i ∈ I₄ →
      Certified w ⟨d,c₀,σ₀,i⟩ t.1 t.2 ∧
      ‖∑ z ∈ bundle w G R ⟨d,c₀,σ₀,i⟩, cost F z‖ ≤
        |(d:ℝ)| * w.x^1134*savings w.Y w.L w.M c₀ t.2 := by
    by_cases h : i ∈ I₄
    · obtain ⟨m,E,hc,hu⟩ := (hi _ h).estimate h₇ h₀
      exact ⟨⟨m,E⟩,fun _ => ⟨hc,hu⟩⟩
    exact ⟨⟨1,∅⟩,fun hi => (h hi).elim⟩
  choose t ht using he
  exact (sum_le_sum (fun i h => (ht _ h).2)).trans (h₀.price_sum
    (allE := fun i => (t i).1) (E₁ := fun i => (t i).2) hi (fun _ h => (ht _ h).1))

end Band

end
end
end Collisions.Bilinear
