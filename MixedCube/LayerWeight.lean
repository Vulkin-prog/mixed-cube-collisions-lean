module

public import MixedCube.LayerHolder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Peeling one shared factor costs one divisor bound in each counting moment -/

namespace Collisions.Layers
open Finset Real Complements Model
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate

variable {ι α : Type*} {m R u v n q p j d : ℕ} {a D B M : ℝ} {S : Finset ι}
    {T : Finset α} {g : α → ℝ} {f : ι → α → ℝ}
    {k : ι → ℕ} {A : Finset (Finset ι)} {w : ι → ℕ → ℝ}


def peel (R m : ℕ) (S : Finset ι) (w : ι → ℕ → ℝ) (i : ι) (k : ℕ) :=
  if i ∈ S then powerMean m (Icc 1 R) (fun d => w i (k*d)) else w i k

structure Budget (R m : ℕ) (w : ι → ℕ → ℝ) (M : ℝ) : Prop where
  nn : ∀ i k, 0 ≤ w i k
  supported : ∀ i k, R < k → w i k = 0
  moment : ∀ i, ∑ k ∈ Icc 1 R, w i k^m ≤ M

theorem Budget.peel_cost (h : Budget R m w M) (hm : 0 < m)
    (hd : DivisorBound R D) (hD : 1 ≤ D) (i : ι) :
    ∑ k ∈ Icc 1 R, (powerMean m (Icc 1 R) (fun d => w i (k*d)))^m ≤ D*M := by
  calc
    _ = ∑ q ∈ Icc 1 R, ∑ _ ∈ q.divisors, w i q^m := by
      rw [sum_split_level]
      refine sum_congr rfl fun k _ => ?_
      rw [powerMean_pow hm (fun d _ => h.nn i (k*d))]
      refine sum_congr rfl fun d _ => ?_
      split
      · rfl
      next he => rw [h.supported i _ (not_le.mp he),zero_pow hm.ne']
    _ ≤ D * ∑ q ∈ Icc 1 R, w i q^m := by
      rw [mul_sum]
      exact sum_le_sum fun q hq => by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hd q hq) (pow_nonneg (h.nn i q) _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.moment i) (zero_le_one.trans hD)

theorem Budget.lower (h : Budget R m w M) (hm : 0 < m)
    (hd : DivisorBound R D) (hD : 1 ≤ D) (S : Finset ι) :
    Budget R m (peel R m S w) (D*M) := by
  constructor
  · intro i k
    unfold peel
    split
    · exact powerMean_nn (fun _ _ => h.nn _ _) _
    exact h.nn _ _
  · intro i k hk
    unfold peel
    split
    · refine le_antisymm (le_of_pow_le_pow_left₀ hm.ne' le_rfl ?_)
        (powerMean_nn (fun _ _ => h.nn _ _) _)
      rw [powerMean_pow hm (fun _ _ => h.nn _ _),zero_pow hm.ne']
      exact le_of_eq (sum_eq_zero fun d hd' => by
        rw [h.supported i _ (hk.trans_le (Nat.le_mul_of_pos_right _ (mem_Icc.mp hd').1)),
          zero_pow hm.ne'])
    exact h.supported _ _ hk
  · intro i
    by_cases hi : i ∈ S
    · simpa only [peel,ite_eq_left hi] using h.peel_cost hm hd hD i
    simp only [peel,ite_eq_right hi]
    have hn := (sum_nonneg fun k _ => pow_nonneg (h.nn i k) m).trans (h.moment i)
    exact (h.moment i).trans (le_mul_of_one_le_left hn hD)

end
end
end Collisions.Layers
