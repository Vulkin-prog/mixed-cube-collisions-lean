module

public import MixedCube.PartnerFibres
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Saving a power at the zero first minor without a third dyadic index -/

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


theorem Stage.u_small (w : Stage) : w.U ≤ w.x^2*w.A*w.S^2 := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  refine max_le ?_ ((div_le_iff₀ w.tp).mpr ?_)
  · have hh := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) w.sLo) w.aone
    exact hh.trans_eq (by ring)
  have he := mul_le_mul w.xone (one_le_mul_of_one_le_of_one_le w.sLo w.t_small)
    zero_le_one (by positivity)
  linarith [mul_le_mul_of_nonneg_right he w.sp.le]

theorem Band.vpos (h₀ : Band w G R J) : 0 < w.V₀ G := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  unfold Stage.V₀ Second.V₀;positivity

theorem vanishing_price (h₀ : Band w G R J) :
    384*w.L/R*partnerPrice w * firstPrice w (2*R) ≤ w.V₀ G / w.A^22 := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hh : w.x^7*w.U*w.V^2*w.A^22 ≤ w.L*w.S^2*G := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) h₀.gone)
    calc
      _ ≤ w.x^7*(w.x^2*w.A*w.S^2)*w.V^2*w.A^22 := by gcongr;exact w.u_small
      _ = w.x^9*w.V^2*w.A^23*w.S^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (w.v_saved _ (by decide) _ (by decide)) (sq_nonneg _)
  have hv : w.U^2*w.T^2 = w.V^2*w.S^2 := by rw [← mul_pow,← mul_pow,w.ratio_eq]
  calc
    _ ≤ 384*w.L/R*partnerPrice w * (w.x^5*w.Y^2*w.L*(2*R)*w.U) :=
      mul_le_mul_of_nonneg_left (w.first_price (by positivity)) (by unfold partnerPrice;positivity)
    _ = 6144*w.x^6*w.Y^2*w.L^2*w.U^3 := by unfold partnerPrice;field_simp;ring
    _ ≤ w.x^7*w.Y^2*w.L^2*w.U^3 := by
      rw [pow_succ' w.x 6];gcongr;linarith [w.large]
    _ ≤ _ := by
      unfold Stage.V₀ Second.V₀
      field_simp
      rw [show w.U^3 = w.U*w.U^2 by ring]
      linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg w.S),
        congrArg (fun z : ℝ => w.x^7*w.U*w.A^22*z) hv]

def useful (o v : Row) := ¬ obstruct o v ∧ ¬ obstruct v o ∧ firstMinor o v ≠ 0

def live (w : Stage) (G R : ℝ) :=
  (twins w G R).filter fun z => useful z.1 z.2

def dropped (w : Stage) (G R : ℝ) := twins w G R \ live w G R

theorem mem_live : z₃ ∈ live w G R ↔ z₃ ∈ twins w G R ∧ useful z₃.1 z₃.2 := mem_filter

theorem dropped_bound (h₀ : Band w G R J) :
    ((dropped w G R).card:ℝ) ≤
      (part w G R).card * (w.x^3*w.U^2) + w.V₀ G/w.A^22 := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hc : 2*(2*w.x*partnerPrice w) ≤ w.x^3*w.U^2 := by
    unfold partnerPrice
    field_simp
    linarith [w.large]
  have hs : dropped w G R ⊆ twins w G R := sdiff_subset
  have hm := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) (part w G R).card)
  refine le_trans (Determinant.partition_count (fun z => obstruct z.1 z.2)
    (fun I hi => obstruction_total (hi.trans hs)) ?_)
    (show _ + ((part w G R).card * (2*w.x*partnerPrice w) + w.V₀ G/w.A^22) ≤ _ by linarith)
  intro I hi he
  refine Determinant.partition_count (fun z => obstruct z.2 z.1)
    (fun K hk => obstruction_swap (hk.trans (hi.trans hs))) ?_
  intro K hk hu
  refine le_trans (vanishing_total h₀ (hk.trans (hi.trans hs)) ?_ ?_) (vanishing_price h₀)
  · intro z hz
    by_contra hn
    exact (mem_sdiff.mp (hi (hk hz))).2 (mem_live.mpr
      ⟨hs (hi (hk hz)),he z (hk hz),hu z hz,hn⟩)
  exact fun z hz h => he z (hk hz) (Or.inl h)

end
end
end Collisions.Bilinear
