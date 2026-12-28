module

public import MixedCube.SumPacket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! # Counting the content divisors and the orientations -/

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


theorem choices_at (h₃ : Present w G R θ) :
    (((w.a*θ.d).natAbs.divisors.card):ℝ) ≤ w.x := by
  have hh : |(θ.d:ℝ)| ≤ w.Y^2 :=
    (h₃.left.minor_small h₀).1.trans (pow_le_pow_left₀ w.lp.le w.ly 2)
  apply w.budget.tau
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_mul,abs_mul]
  exact (mul_le_mul w.a_le hh (abs_nonneg _) (by positivity)).trans
    (by rw [← pow_add];exact w.ymono (by decide))

theorem way_count (h₃ : Present w G R θ) (hi : ∀ i ∈ s₁₀, Present w G R i)
    (hd : ∀ i ∈ s₁₀, i.d = θ.d) :
    Ways s₁₀ (fun i => (i.c,i.signs)) (w.x*16) := by
  refine ways _ (t := (w.a*θ.d).natAbs.divisors ×ˢ univ) ?_ ?_
  · rw [card_product,Nat.cast_mul]
    exact mul_le_mul (h₀.choices_at h₃) (by simp) (by positivity) w.xp.le
  intro i h
  refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨?_,Int.natAbs_ne_zero.mpr
    (mul_ne_zero w.ne h₃.dne)⟩,mem_univ _⟩
  rw [← hd i h,← Int.natCast_dvd];exact (hi _ h).div

theorem content_sum [Fact p₀.Prime] (h₇ : Uniform w p₀ F) (h₃ : Present w G R θ)
    (hi : ∀ i ∈ s₁₀, Present w G R i) (hd : ∀ i ∈ s₁₀, i.d = θ.d) :
    ∑ i ∈ s₁₀, ‖∑ z ∈ bundle w G R i, cost F z‖ ≤ w.x*16*combined w G θ.d := by
  refine sum_choices (h₀.way_count h₃ hi hd) (h₀.combined_nn _) ?_
  intro i h I hI he
  let f (j : Pattern × Pattern) : Packet := ⟨θ.d,i.c,i.signs,j⟩
  have hr (j) (hj : j ∈ I) : f j.tags = j :=
    Packet.mk.injEq .. |>.mpr ⟨(hd j (hI hj)).symm,(congrArg Prod.fst (he _ hj)).symm,
      (congrArg Prod.snd (he _ hj)).symm,rfl⟩
  have ht (j) (hj : j ∈ I.image Packet.tags) : Present w G R (f j) := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    rw [hr k hk];exact hi k (hI hk)
  refine le_trans ?_ (h₀.bundle_total h₇ ht)
  rw [sum_image (show Set.InjOn Packet.tags (↑I) from fun i hi j hj hij =>
    (hr i hi).symm.trans ((congrArg f hij).trans (hr j hj)))]
  exact sum_le_sum fun j hj => le_of_eq (congrArg
    (fun p => ‖∑ z ∈ bundle w G R p, cost F z‖) (hr _ hj).symm)

end Band

end
end
end Collisions.Bilinear
