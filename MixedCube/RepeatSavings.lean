module

public import MixedCube.RepeatCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # Cost of repeated directions relative to the third-square scale -/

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

namespace Band
variable (h₀ : Band w G R J)
include h₀


theorem apos : 0 < w.A₀ G := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  unfold Stage.A₀
  positivity

theorem upper_minor (h₁ : Live w G R z₃) :
    |(minor z₃:ℝ)| ≤ w.x^3*w.L*w.S^2 := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  refine (h₁.d_size h₀).trans ((div_le_iff₀ w.lp).mpr ?_)
  linarith [mul_le_mul_of_nonneg_left h₀.step_bound w.xp.le]

theorem repeat_price :
    allowance w G * w.V₀ G * (2*(2*w.x)^6) * (w.x^3*w.L*w.S^2) ≤
      w.A₀ G / w.A^16 := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hh : w.x^1009*w.A^19*128*w.T^2 ≤ w.L := by
    refine le_trans ?_ (w.margin (by decide : 1012 ≤ 100000) (by decide : 19 ≤ 23))
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (by linarith [w.large] : 128 ≤ w.x) (by positivity : 0 ≤ w.x^1009*w.A^19))
      (pow_le_pow_left₀ w.tp.le w.tHi 2) (sq_nonneg _) (by positivity)) ?_
    exact le_of_eq (by ring)
  unfold allowance Stage.V₀ Second.V₀ Stage.A₀
  field_simp
  linarith

theorem repeat_count (hb : Budget (w.Y^2) w.x) :
    ((thirdPairs w G R \ fresh w G R).card:ℝ) ≤
      allowance w G*w.V₀ G * (2*(2*w.x)^6) := by
  have hv := h₀.count
  unfold census at hv
  have ht (i) (hi : i ∈ thirdPairs w G R \ fresh w G R) :=
    mem_third.mp (mem_sdiff.mp hi).1
  refine by_fibres (ways Prod.fst hv (fun i hi =>
    live_iff.mpr (mem_admitted.mp (ht i hi).1).1)) (by positivity) ?_
  intro i hi I hI he
  refine repeated_partners h₀ hb (mem_admitted.mp (ht _ hi).1).1
    (fun _ hj => (mem_sdiff.mp (hI hj)).1) he ?_
  intro j hj
  rw [← he j hj]
  by_contra hn
  obtain ⟨hl,hu⟩ := mem_sdiff.mp (hI hj)
  exact hu (mem_fresh.mpr ⟨hl,hn⟩)

theorem repeats_deleted (hb : Budget (w.Y^2) w.x) (hf : Controlled w F) :
    ‖∑ z ∈ thirdPairs w G R, cost F z‖ ≤
      w.A₀ G/w.A^16 + ‖∑ z ∈ fresh w G R, cost F z‖ := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  rw [← sum_sdiff (show fresh w G R ⊆ thirdPairs w G R from filter_subset _ _)]
  refine (norm_add_le ..).trans (add_le_add (le_trans (norm_sum_le _ _) ?_) le_rfl)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (h₀.repeat_count hb)
    (by positivity : 0 ≤ w.x^3*w.L*w.S^2)).trans h₀.repeat_price)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i hi => (cost_le hf _).trans (h₀.upper_minor
    (mem_admitted.mp (mem_third.mp (mem_sdiff.mp hi).1).1).1)

end Band

end
end
end Collisions.Bilinear
