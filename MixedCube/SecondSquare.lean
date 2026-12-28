module

public import MixedCube.TwoScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Applying the second Cauchy inequality to the sum and to the term count -/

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


def twins (w : Stage) (G R : ℝ) := matching (part w G R) Row.key

theorem mem_twins :
    z₃ ∈ twins w G R ↔ z₃.1 ∈ part w G R ∧ z₃.2 ∈ part w G R ∧
      z₃.1.key = z₃.2.key := mem_matching

theorem key_eq (he : o₁.key = o₂.key) :
    o₁.g = o₂.g ∧ o₁.s = o₂.s ∧ o₁.t = o₂.t ∧ o₁.l = o₂.l := by
  simpa only [Row.key,Prod.mk.injEq] using he

def secondPrice (w : Stage) (G : ℝ) := w.x*w.Q^2*w.L/G

namespace Band
variable (h₀ : Band w G R J)
include h₀

theorem level : G ≤ w.Q := h₀.g_small.trans
  ((le_self_pow₀ w.lone (by decide)).trans w.q_ge)

theorem one_level : 1 ≤ w.Q/G := (one_le_div h₀.gp).mpr h₀.level

theorem bounds (ho : o ∈ part w G R) (hu : o.g*m ∈ dyad w.Q) (hm : 0 < m) :
    w.Q/G < 2*(m:ℝ) ∧ |(m:ℝ)| ≤ 2*(w.Q/G) := by
  obtain ⟨hv,_,hg,_⟩ := mem_part.mp ho
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have ht := mem_dyad.mp hu
  rw [Int.cast_mul] at ht
  rw [across,abs_of_pos (by exact_mod_cast hv.gp : 0 < (o.g:ℝ))] at hg
  rw [abs_of_pos hp,div_lt_iff₀ h₀.gp,← mul_div_assoc,le_div_iff₀ h₀.gp]
  exact ⟨by linarith [mul_le_mul_of_nonneg_right hg.2.le hp.le],
    by linarith [mul_le_mul_of_nonneg_right hg.1 hp.le]⟩

theorem keys : Ways (part w G R) Row.key (secondPrice w G) := by
  have hG := h₀.gp;have hR := h₀.rp;have hJ := h₀.jp
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have hu : 1 ≤ 2*(w.Q/G) := by linarith [h₀.one_level]
  have hi (i) (hm : i ∈ part w G R) := (mem_part.mp hm).1
  have hg := ways_abs (S := part w G R) Row.g (by linarith [h₀.gone] : 1 ≤ 2*G)
    (fun _ hm => (mem_part.mp hm).2.2.1.2.le)
  have hs := ways_abs (S := part w G R) Row.s hu
    (fun i hm => (h₀.bounds hm (hi i hm).q (hi i hm).sp).2)
  have ht := ways_abs (S := part w G R) Row.t hu
    (fun i hm => (h₀.bounds hm (hi i hm).q' (hi i hm).tp).2)
  have hl := Stage.pool_ways (s₀ := part w G R) Row.l (fun i hm => (hi i hm).l)
  refine (hg.pair (hs.pair (ht.pair hl))).mono ?_
  unfold secondPrice
  field_simp
  linarith [w.large]

theorem square (hγ : ∀ q, ‖γ q‖ ≤ 1) (F : ℤ → ℂ) :
    ‖∑ o ∈ part w G R, firstWeight w F γ o‖^2 ≤
      secondPrice w G * ‖∑ z ∈ twins w G R, doubled (Row.value F) z‖ :=
  square_by Row.key (fun _ hm => mem_image_of_mem _ hm) h₀.keys
    (phases w γ) (phases_le hγ w) _

theorem card_square :
    ((part w G R).card:ℝ)^2 ≤ secondPrice w G * (twins w G R).card := by
  simpa [twins,doubled] using
    square_by Row.key (fun _ hm => mem_image_of_mem _ hm) h₀.keys
      (fun _ => 1) (fun _ => by simp) (fun _ => 1)

end Band

end
end
end Collisions.Bilinear
