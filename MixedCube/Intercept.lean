module

public import MixedCube.LiftCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Two bounds for the oscillation of the residual quadratic polynomial -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {M N D T w H μ b : ℝ} {S : Finset ℤ}
  {q : ℕ} {a t i j : ℤ} {f : ℤ → ℤ}

/-- The lifts f i of a i(i-t) modulo q have a narrow quadratic constraint.
L denotes the correction of the slope tacked onto the original affine row. -/
structure Residual (M N w H μ b : ℝ) (q : ℕ) (a t : ℤ) (S : Finset ℤ) (f : ℤ → ℤ) : Prop where
  mp : 0 < M
  mn : M ≤ N
  qp : 0 < q
  cop : IsCoprime (q:ℤ) a
  gap : |(t:ℝ)| ≤ M
  loc : ∀ i ∈ S, |(i:ℝ)| ≤ 2*M
  line : ∃ L : ℝ, ∀ i ∈ S, |L*((i:ℝ)-t)+(μ+t*H)| ≤ 16/N
  small : 0 ≤ w
  tiny : (q:ℝ)*w ≤ 1
  leading : (q:ℝ)*M^2*|H| ≤ 1
  congr : ∀ i ∈ S, (q:ℤ) ∣ a*i*(i-t)-f i
  close : ∀ i ∈ S, |(f i:ℝ)+q*(H*(i:ℝ)^2+μ*i-b)| ≤ q*w

namespace Residual
variable (h : Residual M N w H μ b q a t S f)
include h

theorem np : 0 < N := h.mp.trans_le h.mn
theorem qr : 0 < (q:ℝ) := by exact_mod_cast h.qp
theorem q1 : 1 ≤ (q:ℝ) := by exact_mod_cast h.qp

theorem osc_line (hi : i ∈ S) (hj : j ∈ S) :
    |((i:ℝ)-j)*(μ+t*H)| ≤ 96*M/N := by
  obtain ⟨L,hL⟩ := h.line
  have bnd (x : ℤ) (hx : x ∈ S) : |(x:ℝ)-t| ≤ 3*M :=
    (abs_sub ..).trans (by linarith [h.loc x hx,h.gap])
  have hu (x : ℤ) (hx : x ∈ S) (y : ℤ) (hy : y ∈ S) :
      |((x:ℝ)-t)*(L*((y:ℝ)-t)+(μ+t*H))| ≤ 3*M*(16/N) := by
    rw [abs_mul]
    exact mul_le_mul (bnd _ hx) (hL _ hy) (abs_nonneg _) (by have := h.mp;positivity)
  rw [show ((i:ℝ)-j)*(μ+t*H) = ((i:ℝ)-t)*(L*((j:ℝ)-t)+(μ+t*H))-
    ((j:ℝ)-t)*(L*((i:ℝ)-t)+(μ+t*H)) by ring]
  exact (abs_sub ..).trans ((add_le_add (hu i hi j hj) (hu j hj i hi)).trans_eq (by ring))

theorem osc (hi : i ∈ S) (hj : j ∈ S) :
    |((f i:ℝ)-f j)+q*(((i:ℝ)-j)*(H*(i+j)+μ))| ≤ 2*q*w := by
  rw [show (f i:ℝ)-f j+q*(((i:ℝ)-j)*(H*(i+j)+μ)) =
    ((f i:ℝ)+q*(H*(i:ℝ)^2+μ*i-b))-((f j:ℝ)+q*(H*(j:ℝ)^2+μ*j-b)) by ring]
  exact (abs_sub ..).trans ((add_le_add (h.close i hi) (h.close j hj)).trans_eq (by ring))

theorem short_osc (hi : i ∈ S) (hj : j ∈ S) {c : ℝ} (hc : |c| ≤ M) :
    (f i:ℝ)-f j ≤ 22+q*|((i:ℝ)-j)*(μ+c*H)| := by
  have hm := h.mp
  have hp := h.qr
  have hh : |(i:ℝ)-j| ≤ 4*M := (abs_sub ..).trans (by linarith [h.loc i hi,h.loc j hj])
  have hg : |(i:ℝ)+j-c| ≤ 5*M :=
    (abs_sub ..).trans ((add_le_add (abs_add_le ..) hc).trans (by linarith [h.loc i hi,h.loc j hj]))
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul hh hg (abs_nonneg _) (by positivity)) (abs_nonneg H)) hp.le
  rw [← abs_mul,← abs_mul] at he
  have ha := mul_le_mul_of_nonneg_left (neg_abs_le (((i:ℝ)-j)*(μ+c*H))) hp.le
  have hb := mul_le_mul_of_nonneg_left (neg_abs_le ((((i:ℝ)-j)*(i+j-c))*H)) hp.le
  linarith only [he,ha,hb,(abs_le.mp (h.osc hi hj)).2,h.leading,h.tiny]

theorem first (hi : i ∈ S) (hj : j ∈ S) :
    (f i:ℝ)-f j ≤ 22+96*q*M/N :=
  (h.short_osc hi hj h.gap).trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (h.osc_line hi hj) h.qr.le)).trans_eq (by ring))

theorem second (hi : i ∈ S) (hj : j ∈ S) :
    (f i:ℝ)-f j ≤ 22+4*q*M*|μ| := by
  have hh : |(i:ℝ)-j| ≤ 4*M := (abs_sub ..).trans (by linarith [h.loc i hi,h.loc j hj])
  have ht := h.short_osc hi hj (by simpa using h.mp.le : |(0:ℝ)| ≤ M)
  rw [zero_mul,add_zero,abs_mul] at ht
  exact ht.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hh (abs_nonneg _)) h.qr.le)).trans_eq (by ring))

end Residual

end
end
end Collisions.Graph
