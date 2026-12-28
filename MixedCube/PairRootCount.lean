module

public import MixedCube.PairEquation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Counting all possible pairs of unit residues above a fixed difference -/

namespace Collisions.Pairs
open Finset
open scoped Classical

@[expose] public section
noncomputable section

variable {x x' i θ : ℚ} {m m' h c : ℤ} {d D k k' P : ℕ}

variable {a b : (ZMod d)ˣ}

variable [NeZero d] {s t r v : ℤ} {z z' : (ZMod d)ˣ × (ZMod d)ˣ}


omit [NeZero d] in
theorem lift_factor {q w : ℕ} (hq : 0 < q) (hw : 0 < w) (he : q*w = d) :
    1 + (d:ℝ)/Real.sqrt q ≤ 2*Real.sqrt d*Real.sqrt w := by
  have hh : (1:ℝ) ≤ Real.sqrt q*w := by
    exact one_le_mul_of_one_le_of_one_le
      (Real.le_sqrt_of_sq_le (by rw [one_pow];exact_mod_cast hq)) (by exact_mod_cast hw)
  rw [← he,Nat.cast_mul,Real.sqrt_mul (by positivity)]
  have he' : (q:ℝ)*w/Real.sqrt q = Real.sqrt q*w := by
    rw [div_eq_iff (by positivity)]
    nlinarith [congrArg (· * (w:ℝ)) (Real.sq_sqrt (Nat.cast_nonneg q))]
  rw [he']
  nlinarith [congrArg (· * Real.sqrt q) (Real.sq_sqrt (Nat.cast_nonneg w))]

omit [NeZero d] in
theorem counted_roots {W : Finset ℤ} {q w : ℕ} (hd : 0 < d) (hw : w ∣ d) (he : q*w = d)
    (hl : ∀ i ∈ W, 0 ≤ i ∧ i < (d:ℤ))
    (hr : ∀ i ∈ W, (q:ℤ) ∣ 1*i*(i-v)-c) :
    (W.card:ℝ) ≤ d.divisors.card*(2*Real.sqrt d*Real.sqrt w) := by
  have hq := Nat.pos_of_dvd_of_pos (show q ∣ d from ⟨_,he.symm⟩) hd
  have hpos := Nat.pos_of_dvd_of_pos hw hd
  let f (i : ℤ) := i%(Fibre.step q:ℤ)
  have hc : (W.image f).card ≤ d.divisors.card :=
    (Fibre.root_classes hq ⟨0,1,by simp⟩ hr).trans
      (card_le_card (Nat.divisors_subset_of_dvd hd.ne' ⟨_,he.symm⟩))
  refine le_trans (by_image f (C := 1+(d:ℝ)/Real.sqrt q) ?_)
    (mul_le_mul (Nat.cast_le.mpr hc) (lift_factor hq hpos he) (by positivity) (by positivity))
  intro i hi
  refine packing (fun x : ℤ => (x:ℝ)) (by positivity) (by positivity) ?_ ?_
  · intro x hx y hy
    have hu := (hl x (mem_filter.mp hx).1).2
    have hv := (hl y (mem_filter.mp hy).1).1
    exact_mod_cast (show x-y ≤ (d:ℤ) by omega)
  · intro x hx y hy hne
    have hh := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    exact (Fibre.step_ge hq).trans (Fibre.int_gap hne (Int.dvd_iff_emod_eq_zero.mpr
      (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hh)))

theorem pair_root_count {W : Finset ((ZMod d)ˣ × (ZMod d)ˣ)}
    (hk : (idx (d*D) θ).Coprime d) (hc : c.natAbs.Coprime d)
    (h : ∀ z ∈ W, Valid D c v θ z) :
    (W.card:ℝ) ≤ d.divisors.card*(2*Real.sqrt d*Real.sqrt (v.natAbs.gcd d)) := by
  by_cases hn : W.Nonempty
  · obtain ⟨y,hy⟩ := hn
    let f (i : (ZMod d)ˣ × (ZMod d)ˣ) := rep i.1
    have hi : Set.InjOn f W := by
      intro i hi j hj he
      have hh : i.1.val = j.1.val := by rw [← rep_eq,← rep_eq]; exact congrArg Int.cast he
      exact Prod.ext (Units.ext hh) (Units.ext (by rw [(h i hi).shift,(h j hj).shift,hh]))
    rw [← card_image_of_injOn hi]
    refine counted_roots (NeZero.pos d) (Nat.gcd_dvd_right ..)
      (Nat.div_mul_cancel (Nat.gcd_dvd_right ..)) ?_
      (v := -v) (c := rep y.1*(rep y.1+v)) ?_
    · intro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact ⟨Int.natCast_nonneg _,by unfold f rep;exact_mod_cast ZMod.val_lt i.1.val⟩
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact (h i hi).root (h y hy) hk hc
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]; positivity

end
end
end Collisions.Pairs
