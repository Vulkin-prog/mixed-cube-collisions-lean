module

public import MixedCube.TranslatedHyperbola
public import KloostermanComplements.Tags
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Counting signed divisors in successive fibres -/

namespace Collisions.Column
open Finset Real Filter Complements Plane Rows Amplification
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology

variable {ι κ μ : Type*} {S : Finset ι} {f : ι → κ} {g : ι → μ}
  {a b c d p q r s t u v w i j k l m n x y z : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ : ℝ} {e h o : ℕ}

theorem signed_ways (hb : Budget Y T) (f : ι → ℤ)
    (hn : z ≠ 0) (hh : |(z:ℝ)| ≤ Y^20) (hd : ∀ i ∈ S, f i ∣ z) :
    Ways S f (2*T) := by
  have ht := hb.tau z.natAbs (by simpa using hh)
  exact ways f (FreeNumerator.card_signs ht) fun i hi => (FreeNumerator.mem_signs hn).mpr (hd i hi)

theorem by_fibres [DecidableEq κ] (hf : Ways S f U) (hv : 0 ≤ V)
    (h : ∀ j ∈ S, ∀ I : Finset ι, I ⊆ S → (∀ i ∈ I, f i = f j) → (I.card:ℝ) ≤ V) :
    (S.card:ℝ) ≤ U*V := by
  exact price (P := fun i => i ∈ S) (fun _ hi => hi) hf hv fun j hj I hI =>
    h j hj I (fun i hi => (hI i hi).1) (fun i hi => (hI i hi).2)

theorem short_bound {x y : ℤ} (hx : |(x:ℝ)| ≤ Y^2) (hy : |(y:ℝ)| ≤ Y^2) :
    |((x*y:ℤ):ℝ)| ≤ Y^4 := by
  rw [Int.cast_mul,abs_mul]
  exact (mul_le_mul hx hy (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)

theorem narrow_diff {x y : ℤ} (hy : 2 ≤ Y) (hx : |(x:ℝ)| ≤ Y^4) (hz : |(y:ℝ)| ≤ Y^4) :
    |((x-y:ℤ):ℝ)| ≤ Y^5 := by
  rw [Int.cast_sub]
  refine (abs_sub _ _).trans ((add_le_add hx hz).trans ?_)
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right hy (by positivity)).trans_eq (by ring)

end
end
end Collisions.Column
