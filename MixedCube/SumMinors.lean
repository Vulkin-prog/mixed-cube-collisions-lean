module

public import MixedCube.SumContent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # Summation of the two prices over signed minors -/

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


theorem price_minor (hi : ∀ i ∈ s₁₀, Present w G R i) :
    (∑ d ∈ s₁₀.image Packet.d, w.x*16*combined w G d) ≤
      w.x*16*(3*(w.x^3*w.L*w.S^2)^2*allCost w G + 2*w.x^10*activeCost w G) := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  let I := s₁₀.image Packet.d
  let H := w.x^3*w.L*w.S^2
  have ha (d) (hd : d ∈ I) : d ≠ 0 ∧ |(d:ℝ)| ≤ w.Y^20 := by
    obtain ⟨i,h,rfl⟩ := mem_image.mp hd
    exact ⟨(hi _ h).dne,((hi _ h).left.minor_small h₀).1.trans
      ((w.yl (by decide)).trans (le_self_pow₀ w.yone (by decide)))⟩
  have hb (d) (hd : d ∈ I) : |(d:ℝ)| ≤ H := by
    obtain ⟨i,h,rfl⟩ := mem_image.mp hd
    exact (hi _ h).d_upper h₀
  have hu : (I.card:ℝ) ≤ 3*H := by
    rcases I.eq_empty_or_nonempty with h|⟨d,hd⟩
    · rw [h,card_empty,Nat.cast_zero];unfold H;positivity
    have hh := (Bilinear.step_bound (one_dvd _) (ha d hd).1).trans (hb d hd)
    simp only [Int.cast_one,abs_one] at hh
    exact (Nat.cast_le.mpr (card_le_card (show I ⊆ Plane.axis H from
      fun d h => mem_axis.mpr (hb _ h)))).trans (axis_size hh)
  have he : ∑ d ∈ I, |(d:ℝ)| ≤ 3*H^2 := by
    refine (sum_le_card_nsmul I _ H hb).trans ?_
    rw [nsmul_eq_mul,sq H,← mul_assoc 3 H H]
    exact mul_le_mul_of_nonneg_right hu (by unfold H;positivity : 0 ≤ H)
  unfold combined
  rw [← mul_sum,sum_add_distrib,← sum_mul,← sum_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right he h₀.prices.1)
    (mul_le_mul_of_nonneg_right (harmonic_minor w I ha) h₀.prices.2)) (by positivity)

theorem collected [Fact p₀.Prime] (h₇ : Uniform w p₀ F) :
    ‖∑ z ∈ fresh w G R, cost F z‖ ≤
      w.x*16*(3*(w.x^3*w.L*w.S^2)^2*allCost w G + 2*w.x^10*activeCost w G) := by
  let I := (fresh w G R).image (packet w)
  have hi (i) (h : i ∈ I) : Present w G R i := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact packet_present hz
  rw [← sum_fiberwise_of_maps_to (t := I) (g := packet w) (fun _ hz => mem_image_of_mem _ hz)]
  refine (norm_sum_le _ _).trans (le_trans ?_ (h₀.price_minor hi))
  rw [← sum_fiberwise_of_maps_to (t := I.image Packet.d) (g := Packet.d)
    (fun _ h => mem_image_of_mem _ h)]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨i,h,rfl⟩ := mem_image.mp hd
  exact h₀.content_sum h₇ (hi _ h) (fun _ hj => hi _ (mem_filter.mp hj).1)
    (fun _ hj => (mem_filter.mp hj).2)

end Band

end
end
end Collisions.Bilinear
