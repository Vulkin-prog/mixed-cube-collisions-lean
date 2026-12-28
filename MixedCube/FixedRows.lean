module

public import MixedCube.PinCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Lemma 8.1 for two fixed ordered directions -/

namespace Collisions.Column
open Finset Real Filter Complements Plane Rows Amplification
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology

variable {ι κ μ : Type*} {S : Finset ι} {f : ι → κ} {g : ι → μ}
  {a b c d p q r s t u v w i j k l m n x y z : ℤ} {X Z A B C D : Point}
  {Y H R J G L M N Q E U V K T W ε δ Δ σ : ℝ} {e o : ℕ}

variable {π₁ π₂ π₃ : Pattern} {I : Finset Pattern} {v₁ v₂ v₃ : Arm}
    {s₁ s₂ t₁ t₂ u₁ u₂ n₁ n₂ : ℤ}

variable (h : Small Y a X Z) (hb : Budget Y T)
    (hi : ∀ i ∈ I, Fits Y a d X Z i)
    (he : ∀ i ∈ I, ∀ j ∈ I, parallel i.first j.first ∧ parallel i.last j.last)
include h hb hi he

theorem pinned : (I.card:ℝ) ≤ (2*T)^6 := by
  rcases I.eq_empty_or_nonempty with h₀|⟨j,hj⟩
  · rw [h₀,card_empty,Nat.cast_zero];positivity
  have ht := (hi j hj).targets
  have ha := signed_ways (S := I) hb (fun i => i.left.p) ht.1 (h.first_size (hi j hj))
    (fun i hm => ((hi i hm).divides (he j hj i hm).1 (he j hj i hm).2).1)
  have hc := signed_ways (S := I) hb (fun i => i.right.p) ht.2 (h.last_size (hi j hj))
    (fun i hm => ((hi i hm).divides (he j hj i hm).1 (he j hj i hm).2).2)
  rw [show (2*T)^6 = 2*T*(2*T) * (2*T)^4 by ring]
  refine by_fibres (V := (2*T)^4) (ha.pair hc) (by positivity) ?_
  intro k hk J hs hu
  exact ratio_count (I := J) (π₁ := k) h hb (fun i hm => hi i (hs hm))
    (fun i hm j hj => he i (hs hm) j (hs hj)) hu (hi k hk)

omit h hb hi he in
theorem lemma_8_1 (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ (a d : ℤ) (X Z A B : Point) (I : Finset Pattern),
      Small Y a X Z → A ≠ 0 → B ≠ 0 →
      (∀ i ∈ I, Fits Y a d X Z i) →
      (∀ i ∈ I, parallel A i.first ∧ parallel B i.last) →
      (I.card:ℝ) ≤ Y^ε := by
  have ht : 0 < ε/12 := by positivity
  filter_upwards [budget_eventually ht,eventually_rpow_dominates (2^6)
    (show ε/2 < ε by linarith)] with Y hY hB a d X Z A B I h hA hB' hi he
  refine (pinned h hY hi (fun i hi j hj =>
    ⟨parallel_chain hA (he i hi).1 (he j hj).1,
      parallel_chain hB' (he i hi).2 (he j hj).2⟩)).trans ?_
  rw [mul_pow,← Real.rpow_mul_natCast (zero_le_one.trans hY.scale),
    show (ε/12)*(↑(6:ℕ):ℝ) = ε/2 by push_cast;ring]
  exact hB

end
end
end Collisions.Column
