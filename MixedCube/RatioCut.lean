module

public import MixedCube.WeightedGcd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! # A single lower cutoff for the ratio and the total discard cost -/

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


namespace Stage
variable (w : Stage)

def cut := w.L*w.S*w.T/(w.V*w.A)

theorem cut_pos : 0 < w.cut := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  unfold cut;positivity

theorem first_price (hr : 0 ≤ R) :
    firstPrice w R ≤ w.x^5*w.Y^2*w.L*R*w.U := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  calc
    _ = 21565440*w.x^3*(w.M*w.N)*w.L*R*w.U := by unfold firstPrice;ring
    _ ≤ w.x*w.x^3*(w.x*w.Y^2)*w.L*R*w.U := by
      gcongr ?_ * w.x^3 * ?_ * _ * _ * _
      · linarith [w.large]
      · exact w.mn
    _ = _ := by ring

theorem cut_price : firstPrice w w.cut ≤ w.x^5*w.W₀/w.A := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  refine (w.first_price w.cut_pos.le).trans_eq ?_
  unfold cut W₀
  field_simp
  linarith [w.ratio_eq]

end Stage

def keptRows (w : Stage) := (rows w).filter fun o => w.cut ≤ |(o.r:ℝ)|

theorem mem_keptRows : o ∈ keptRows w ↔ o.Valid w ∧ w.cut ≤ |(o.r:ℝ)| := by
  rw [keptRows,mem_filter,mem_rows]

theorem small_ratios (w : Stage) :
    (((rows w) \ (keptRows w)).card:ℝ) ≤ w.x^5*w.W₀/w.A := by
  have ht (i) (hi : i ∈ rows w \ keptRows w) := mem_rows.mp (mem_sdiff.mp hi).1
  refine (weighted_drop Row.height (fun i hi => (ht i hi).hpos)).trans
    ((first_count ht w.cut_pos.le ?_).trans w.cut_price)
  intro i hi
  exact le_of_not_ge (fun hu => (mem_sdiff.mp hi).2 (mem_keptRows.mpr ⟨ht i hi,hu⟩))

theorem second_trim (hf : Controlled w F) (hγ : ∀ q, ‖γ q‖ ≤ 1) :
    ‖∑ e ∈ firstPairs w, doubled (signalA F γ) e‖ ≤ 2*w.x^5*w.W₀/w.A +
      ‖∑ o ∈ keptRows w, firstWeight w F γ o‖ := by
  refine (first_trim hf hγ).trans ?_
  rw [sum_rows hf]
  have hu := trim (filter_subset _ _) _ (fun o _ => weight_le hf hγ o) (small_ratios w)
  have he : w.W₀/w.A^20 ≤ w.x^5*w.W₀/w.A :=
    div_le_div₀ (mul_nonneg (pow_nonneg w.xp.le _) w.Wpos.le)
      (le_mul_of_one_le_left w.Wpos.le (one_le_pow₀ w.xone)) w.ap
      (le_self_pow₀ w.aone (by decide))
  exact (add_le_add he hu).trans_eq (by unfold keptRows;ring)

theorem Row.Valid.grow (h : o.Valid w) :
    (o.g:ℝ)*|(o.r:ℝ)| ≤ w.x^2*w.L*w.S*w.T := by
  have := w.xp;have := w.yp;have := w.lp;have := w.sp;have := w.tp;have := w.np
  have := w.mp;have := w.qp;have := w.up;have := w.vp;have := w.pp;have := w.ap
  have he : (o.g:ℝ)*o.r*o.n = ((o.g*o.s:ℤ):ℝ)*o.p - ((o.g*o.t:ℤ):ℝ)*o.l := by
    have hu := congrArg (Int.cast (R := ℝ)) h.rel
    unfold Row.diff at hu
    push_cast at hu ⊢
    linear_combination -(o.g:ℝ)*hu
  have hg : 0 < (o.g:ℝ) := by exact_mod_cast h.gp
  have hn := (mem_dyad.mp h.n).1
  have hu (q p : ℤ) (hq : q ∈ dyad w.Q) (hp : p ∈ w.pool) :
      |(q:ℝ)*p| ≤ 2*w.Q*(64*w.L) := by
    rw [abs_mul,abs_of_pos (w.qp.trans (mem_dyad.mp hq).1)]
    exact mul_le_mul (mem_dyad.mp hq).2 (Stage.pool_le hp) (abs_nonneg _) (by positivity)
  have hd := (abs_sub ((↑(o.g*o.s:ℤ):ℝ)*o.p) ((↑(o.g*o.t:ℤ):ℝ)*o.l)).trans
    (add_le_add (hu _ _ h.q h.p) (hu _ _ h.q' h.l))
  rw [← he,abs_mul,abs_mul,abs_of_pos hg,abs_of_pos (w.np.trans hn)] at hd
  refine le_of_mul_le_mul_right ?_ w.np
  refine (mul_le_mul_of_nonneg_left hn.le (by positivity : 0 ≤ (o.g:ℝ)*|(o.r:ℝ)|)).trans (hd.trans ?_)
  unfold Stage.Q
  have hh := mul_le_mul_of_nonneg_left w.nLo
    (show 0 ≤ w.x*w.L*w.T by positivity)
  linarith [mul_le_mul_of_nonneg_right (by linarith [w.large] : 256 ≤ w.x)
    (show 0 ≤ w.Y*w.L*w.T by positivity)]

end
end
end Collisions.Bilinear
