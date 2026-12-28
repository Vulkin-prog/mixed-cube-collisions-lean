module

public import KloostermanComplements.LinearReturn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A reduced linear approximation with one level for all the hits -/

namespace Collisions.Recurrence
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {H K w u v : ℝ} {s : Finset ℤ}

/-- An explicit form of the linear test in Section 2, including both the
congruence of the hits and the equality of their real lifts. -/
theorem linear_test (hh : 1 ≤ H) (hk : 12 ≤ K) (hw : 4096*H*w ≤ K)
    (hs : K ≤ s.card) (h : ∀ i ∈ s, Hits H u v w i) :
    ∃ (q : ℕ) (p : ℤ), 0 < q ∧ IsCoprime (q:ℤ) p ∧ (q:ℝ) ≤ 1024*H/K ∧
      |q*u-p| ≤ 24*w/K ∧
      ∀ i ∈ s, ∀ j ∈ s, (q:ℤ) ∣ i-j ∧
        level u v p q i = level u v p q j := by
  have hp := zero_lt_one.trans_le hh
  have ht : 0 < K := by linarith
  let D := H/K
  have hd : 0 < D := by unfold D;positivity
  have hm : 12*D ≤ H := by unfold D;field_simp;linarith
  have he : 4096*D*w ≤ 1 := by unfold D;field_simp;linarith
  have hc : H/D ≤ s.card := by rwa [show H/D = K by unfold D;field_simp]
  obtain ⟨a,ha⟩ := card_pos.mp (by exact_mod_cast ht.trans_le hs)
  obtain ⟨p,q,hq⟩ := rational_direction hh u
  have hu := level_den hq hp hd h hc he
  have hl (i : ℤ) (hi : i ∈ s) (j : ℤ) (hj : j ∈ s) :=
    common_level hq hu he (h i hi) (h j hj)
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  obtain ⟨b,hb,hb'⟩ := distant_hit hq' hd hm hc (fun i hi => level_dvd hq (hl i hi a ha))
  have hr := (mul_le_mul_of_nonneg_left hb' (abs_nonneg _)).trans
    (level_refine hq (h a ha) (h b hb) (hl b hb a ha))
  refine ⟨q.toNat,p,by have := hq.pos;omega,?_⟩
  rw [Int.toNat_of_nonneg hq.pos.le,← Int.cast_natCast,Int.toNat_of_nonneg hq.pos.le]
  refine ⟨hq.cop,hu.trans_eq (by unfold D;ring),?_,fun i hi j hj =>
    ⟨level_dvd hq (hl i hi j hj),hl i hi j hj⟩⟩
  unfold D at hr
  field_simp at hr ⊢
  linarith

theorem linear_near (hh : 1 ≤ H) (hk : 12 ≤ K) (hw : 4096*H*w ≤ K)
    (hs : K ≤ s.card) (h : ∀ i ∈ s, Hits H u v w i) :
    ∃ q : ℤ, 0 < q ∧ (q:ℝ) ≤ 1024*H/K ∧ Near (q*u) (24*w/K) := by
  obtain ⟨q,p,hq,_,hb,he,_⟩ := linear_test hh hk hw hs h
  exact ⟨q,by exact_mod_cast hq,by simpa using hb,p,by simpa using he⟩

end
end
end Collisions.Recurrence
