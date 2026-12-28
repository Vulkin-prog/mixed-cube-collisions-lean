module

public import MixedCube.AllRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # All coprimalities forced by the first congruences -/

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


namespace Row.Valid
variable (h₁ : Valid w o)
include h₁

theorem np : 0 < o.n := pos_dyad h₁.n
theorem mp : 0 < o.m := pos_dyad h₁.m
theorem yp : 0 < o.y := pos_dyad h₁.y
theorem lp : 0 < o.l := Stage.pool_pos h₁.l
theorem pp : 0 < o.p := Stage.pool_pos h₁.p
theorem lprime : Prime o.l := (Stage.pool_prime h₁.l).1
theorem prime : Prime o.p := (Stage.pool_prime h₁.p).1
theorem diff_ne : o.diff ≠ 0 := h₁.rel ▸ mul_ne_zero h₁.rn h₁.np.ne'
theorem la : IsCoprime o.l w.a := h₁.lprime.coprime_iff_not_dvd.mpr (Stage.pool_ne h₁.l)
theorem pa : IsCoprime o.p w.a := h₁.prime.coprime_iff_not_dvd.mpr (Stage.pool_ne h₁.p)

theorem sl : IsCoprime o.s o.l := h₁.lc.of_mul_right_left.of_mul_right_right.symm
theorem ps : IsCoprime o.p o.s := h₁.pc.of_mul_right_left.of_mul_right_right
theorem tl : IsCoprime o.t o.l := h₁.lc.of_mul_right_right.symm
theorem pt : IsCoprime o.p o.t := h₁.pc.of_mul_right_right
theorem qm : IsCoprime (o.g*o.s) o.m :=
  (coprime_on_support (h₁.ga.mul_left h₁.sa) h₁.fst).1
theorem qn : IsCoprime (o.g*o.s) o.n :=
  (coprime_on_support (h₁.ga.mul_left h₁.sa) h₁.fst).2
theorem ty : IsCoprime (o.g*o.t) o.y :=
  (coprime_on_support (h₁.ga.mul_left h₁.ta) h₁.snd).1
theorem tn : IsCoprime (o.g*o.t) o.n :=
  (coprime_on_support (h₁.ga.mul_left h₁.ta) h₁.snd).2

theorem sr : IsCoprime o.s o.r := by
  have he : IsCoprime o.s (o.r*o.n) := by
    rw [← h₁.rel,diff,sub_eq_add_neg]
    exact (h₁.st.mul_right h₁.sl).neg_right.mul_add_left_right _
  exact he.of_mul_right_left

theorem tr : IsCoprime o.t o.r := by
  have he : IsCoprime o.t (o.r*o.n) := by
    rw [← h₁.rel,diff,sub_eq_add_neg,← mul_neg]
    exact (h₁.st.symm.mul_right h₁.pt.symm).add_mul_left_right _
  exact he.of_mul_right_left

theorem prn : IsCoprime o.p (o.r*o.n) := by
  rw [← h₁.rel,diff,sub_eq_add_neg]
  exact (h₁.pt.mul_right h₁.pl).neg_right.mul_add_right_right _

theorem lrn : IsCoprime o.l (o.r*o.n) := by
  rw [← h₁.rel,diff,sub_eq_add_neg,← neg_mul]
  exact (h₁.sl.symm.mul_right h₁.pl.symm).add_mul_right_right _

theorem pr : IsCoprime o.p o.r := h₁.prn.of_mul_right_left
theorem lr : IsCoprime o.l o.r := h₁.lrn.of_mul_right_left
theorem pn : IsCoprime o.p o.n := h₁.prn.of_mul_right_right
theorem ln : IsCoprime o.l o.n := h₁.lrn.of_mul_right_right

theorem fst_dvd : o.g ∣ o.m*o.n-w.a := dvd_of_mul_right_dvd h₁.fst
theorem fst_size : |((o.m*o.n-w.a:ℤ):ℝ)| ≤ w.Y^20 :=
  (narrow_diff w.reserve.ytwo (short_bound (w.dyad_le w.m_high h₁.m)
    (w.dyad_le w.n_global h₁.n)) w.a_le).trans (w.ymono (by decide))

end Row.Valid

end
end
end Collisions.Bilinear
