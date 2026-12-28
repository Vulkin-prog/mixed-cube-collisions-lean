module

public import MixedCube.BareMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Counting frames with one prescribed large divisor -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column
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


theorem u_count (hp : seen w G R θ.d π₁) (hc : 0 < θ.c)
    (hi : ∀ i ∈ B₁, Bare w θ π₁ η₁ i) (ht : 0 < t)
    (hs : ∀ i ∈ B₁, (reading θ π₁ i).s = s)
    (ht' : ∀ i ∈ B₁, (reading θ π₁ i).t = t) :
    (B₁.card:ℝ) ≤ 2*(t.gcd s:ℝ) := by
  rw [← mul_one 2]
  refine line_spacing (fun i => (reading θ π₁ i).u) ht (by norm_num) ?_ ?_ ?_
  · intro i h j hj
    have hu := (hi i h).bounds.upper
    rw [ht' i h] at hu
    rw [one_mul,← Int.cast_sub,Int.cast_le]
    have := (hi j hj).bounds.lower
    omega
  · intro i h j hj
    have ha := (hi i h).bez hp
    have hb := (hi j hj).bez hp
    rw [hs i h,ht' i h] at ha
    rw [hs j hj,ht' j hj] at hb
    exact ⟨(reading θ π₁ i).v-(reading θ π₁ j).v,by linear_combination ha - hb⟩
  intro i h j hj he
  exact (hi i h).unique hp hc (hi j hj) ((hs _ h).trans (hs _ hj).symm)
    ((ht' _ h).trans (ht' _ hj).symm) he

theorem divisor_count (w : Stage) (f g : ι → ℤ)
    (hf : ∀ i ∈ s₀, 0 < f i ∧ (f i:ℝ) ≤ 2*w.Q)
    (hg : ∀ i ∈ s₀, 0 < g i ∧ (g i:ℝ) ≤ 2*w.Q)
    (he : ∀ i ∈ s₀, ∀ I ⊆ s₀, (∀ j ∈ I, f j = f i) →
      ∀ k ∈ I, ∀ S ⊆ I, (∀ j ∈ S, g j = g k) →
        (S.card:ℝ) ≤ 2*((f i).gcd (g k):ℝ))
    (hl : w.L^20 < (i₀:ℝ)) (hd : ∀ i ∈ s₀, (i₀:ℤ) ∣ f i) :
    (s₀.card:ℝ) ≤ w.x^2*w.Y^2/w.L^19 := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hn := lt_trans (show 0 < w.L^20 by positivity) hl
  have ht := ways_multiples f (by positivity : 0 ≤ 2*w.Q)
    (by have := Nat.cast_pos.mp hn;positivity : (i₀:ℤ) ≠ 0)
    (fun i hi => by rw [abs_of_pos (Int.cast_pos.mpr (hf i hi).1)];exact (hf _ hi).2)
    (fun i hi => (hf _ hi).1.ne') hd
  refine le_trans (by_fibres ht (by positivity : 0 ≤ 2*w.x*(3*(2*w.Q)*2)) ?_) ?_
  · intro i hi I hI he'
    have hh : |(f i:ℝ)| ≤ w.Y^20 := by
      rw [abs_of_pos (Int.cast_pos.mpr (hf i hi).1)]
      have ht' : 2*w.Q ≤ w.Y^3 := by
        refine (mul_le_mul (by linarith [w.ly,w.reserve.large] : 2 ≤ w.Y)
          w.q_high w.qp.le w.yp.le).trans ?_
        linarith [mul_le_mul_of_nonneg_right w.ly (sq_nonneg w.Y)]
      exact (hf _ hi).2.trans (ht'.trans (w.ymono (by decide)))
    exact variable_gcd w g (hf i hi).1 hh (by positivity) (by positivity)
      (fun _ hj => hg _ (hI hj)) (he i hi I hI he')
  rw [Int.cast_natCast,Nat.abs_cast]
  have hq : w.Q^2 ≤ w.Y^2*w.L := by
    rw [Stage.Q,mul_pow]
    exact mul_le_mul_of_nonneg_left w.t_sq (sq_nonneg _)
  have he' : 144*w.Q^2 ≤ w.x*(w.Y^2*w.L) := mul_le_mul
    (by linarith [w.large]) hq (sq_nonneg _) w.xp.le
  apply le_of_mul_le_mul_right _ hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl.le (by positivity :
    0 ≤ w.x^2*w.Y^2/w.L^19))
  field_simp
  linarith

end
end
end Collisions.Bilinear
