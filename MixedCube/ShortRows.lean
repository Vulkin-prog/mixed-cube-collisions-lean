module

public import MixedCube.ActiveSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Height four for signed numerators and denominators -/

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


theorem arm_rows (h₀ : Band w G R J) (ho : o ∈ part w G R) :
    |(o.r:ℝ)| ≤ w.L^2/2 ∧ |(o.j w:ℝ)| ≤ w.L^2/2 ∧ |(o.k w:ℝ)| ≤ w.L^2/2 := by
  obtain ⟨ha,hb,hc,_⟩ := h₀.arm_safe (by decide : 1 ≤ 89999) ho
  have hh (t : ℝ) (ht : w.x^1*|t| ≤ w.L^2) : |t| ≤ w.L^2/2 := by
    rw [pow_one] at ht
    linarith [mul_le_mul_of_nonneg_right (by linarith [w.large] : 2 ≤ w.x) (abs_nonneg t)]
  exact ⟨hh _ ha,hh _ hb,hh _ hc⟩

theorem arm_num (hv : |(v₁.r:ℝ)| ≤ L^2/2 ∧ |(v₁.j:ℝ)| ≤ L^2/2 ∧ |(v₁.k:ℝ)| ≤ L^2/2)
    (hu : |(v₂.r:ℝ)| ≤ L^2/2 ∧ |(v₂.j:ℝ)| ≤ L^2/2 ∧ |(v₂.k:ℝ)| ≤ L^2/2) :
    size (v₁.row v₂) ≤ L^4 := by
  have hh (a b : ℤ) (ha : |(a:ℝ)| ≤ L^2/2) (hb : |(b:ℝ)| ≤ L^2/2) :
      |((a*b:ℤ):ℝ)| ≤ L^4/2 := by
    rw [Int.cast_mul,abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans (by nlinarith [sq_nonneg (L^2)])
  simp only [Arm.row,size]
  rw [mul_sub,Int.cast_sub,Int.cast_sub]
  exact max_le ((abs_sub ..).trans (by linarith [hh _ _ hv.2.2 hu.1,hh _ _ hv.1 hu.2.1]))
    ((abs_sub ..).trans (by linarith [hh _ _ hv.1 hv.2.1,hh _ _ hv.1 hv.2.2]))

namespace seen
variable (h₁ : seen w G R d π₁)
include h₁

theorem short_num (h₀ : Band w G R J) :
    size π₁.first ≤ w.L^4 ∧ size π₁.last ≤ w.L^4 := by
  obtain ⟨z,hz,_,rfl⟩ := h₁
  refine ⟨arm_num (v₁ := z.1.arm w) (v₂ := z.2.arm w)
    (arm_rows h₀ hz.left) (arm_rows h₀ hz.right),?_⟩
  have hh := arm_num (v₁ := (pairTag w z).right) (v₂ := (pairTag w z).left)
    (arm_rows h₀ hz.right) (arm_rows h₀ hz.left)
  rw [last_swap] at hh
  simpa only [size,Int.cast_neg,abs_neg,max_comm] using hh

theorem short_den (h₀ : Band w G R J) (hp : p ∈ w.pool) :
    |((π₁.minor*p:ℤ):ℝ)| ≤ w.L^4 := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  obtain ⟨z,hz,rfl,rfl⟩ := h₁
  rw [hz.minor_eq.2,Int.cast_mul,Int.cast_mul,abs_mul,abs_mul]
  have hh := h₀.minor_safe (by decide : 3 ≤ 90000)
  have he : w.x^2*|(minor z:ℝ)| ≤ w.L^2 := by
    refine (mul_le_mul_of_nonneg_left (hz.d_size h₀) (sq_nonneg _)).trans (le_trans ?_ hh)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
      (by positivity) w.aone) (by positivity : 0 ≤ R*J/w.L))
    exact le_of_eq (by ring)
  refine (mul_le_mul (mul_le_mul (Stage.pool_le hz.fst.l) le_rfl (abs_nonneg _)
    (by positivity)) (Stage.pool_le hp) (abs_nonneg _) (by positivity)).trans ?_
  have hx : 64^2*|(minor z:ℝ)| ≤ w.L^2 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
      (by linarith [w.large] : 64 ≤ w.x) 2) (abs_nonneg _)).trans he
  linarith [mul_le_mul_of_nonneg_right hx (sq_nonneg w.L)]

end seen

end
end
end Collisions.Bilinear
