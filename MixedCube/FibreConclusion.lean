module

public import MixedCube.QuadraticFibres
public import MixedCube.DivisorLoss
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Uniform estimates for quadratic residues, with both constants independent of the arc -/

namespace Collisions.Fibre
open Finset Filter
open scoped Classical

@[expose] public section
noncomputable section

variable {ε : ℝ}

/-- Standard representatives in an arbitrary closed arc of length U. -/
def hits (q : ℕ) (a t : ℤ) (b U : ℝ) :=
  (Ico 0 (q:ℤ)).filter fun x : ℤ =>
    ∃ k : ℤ, (a*x*((x:ℝ)-t)/q-k) ∈ Set.Icc b (b+U)

theorem mem_hits {q : ℕ} {a t x : ℤ} {b U : ℝ} :
    x ∈ hits q a t b U ↔ 0 ≤ x ∧ x < q ∧
      ∃ k : ℤ, (a*x*((x:ℝ)-t)/q-k) ∈ Set.Icc b (b+U) := by
  simp only [hits,mem_filter,mem_Ico,and_assoc]

/-- Lemma 2.2, both parts. Any fixed multiple of X is allowed. -/
theorem lemma_2_2 (C : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ C*X →
      ∀ a t : ℤ, IsCoprime (q:ℤ) a →
        (∀ b U : ℝ, 0 ≤ U →
          ((hits q a t b U).card:ℝ) ≤ 8*X^ε*(q*U+Real.sqrt q)) ∧
        Real.sqrt q ≤ step q ∧
        ∀ (c : ℤ) (s : Finset ℤ), (∀ x ∈ s, (q:ℤ) ∣ a*x*(x-t)-c) →
          ((s.image fun x => x%(step q:ℤ)).card:ℝ) ≤ X^ε := by
  filter_upwards [budget_eventually he,eventually_ge_atTop C] with X h hc q hq hu a t ha
  have hp := zero_lt_one.trans_le h.scale
  have ht := h.tau q (hu.trans ((mul_le_mul_of_nonneg_right hc hp.le).trans (by
    rw [← sq]
    exact pow_le_pow_right₀ h.scale (by decide))))
  refine ⟨fun b U hw => ?_,step_ge hq,fun c s hs =>
    (Nat.cast_le.mpr (root_classes hq ha hs)).trans ht⟩
  have hh : ∀ x ∈ hits q a t b U, ∀ y ∈ hits q a t b U, (x:ℝ)-y ≤ q := by
    intro x hx y hy
    exact_mod_cast (show x-y ≤ (q:ℤ) from (sub_le_self _ (mem_hits.mp hy).1).trans
      (mem_hits.mp hx).2.1.le)
  refine (arc (b := b) (t := t) hq ha hw hh (fun x hx => (mem_hits.mp hx).2.2)).trans ?_
  refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_
  linarith [show 0 ≤ X^ε*Real.sqrt q by positivity]

end
end
end Collisions.Fibre
