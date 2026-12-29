module

public import MixedCube.TrLong
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # One exceptional set for all units of small rational height and all long intervals -/

namespace Collisions.Transfer
open Finset Real Filter Progressions
open scoped Classical

@[expose] public section
noncomputable section

open FreeNumerator (upto mem_upto upto_pos)
variable {η ε γ δ σ X Q U B s t y : ℝ} {a : ℤ} {q c : ℕ}

/-- A common exceptional set for all classes and all long intervals. -/
def Exceptional (X η κ : ℝ) :=
  ∃ S : Finset ℕ, S ⊆ upto (level X η) ∧
    (∑ q ∈ S, 1/(q.totient:ℝ)) ≤ X^(-κ) ∧ (S.card:ℝ) ≤ level X η * X^(-κ) ∧
    ∀ q ∈ upto (level X η), q ∉ S → ∀ c ∈ Classes q (X^κ),
      ∀ s t : ℝ, 0 ≤ s → t ≤ X → X^(1-κ) ≤ t-s →
        (t-s)/(2*q.totient) ≤ primeCount (slice (cells s t) q c)*Real.log X ∧
        ∃ n ∈ slice (cells s t) q c, n.Prime

theorem exceptional_count (hQ : 0 ≤ Q) {S : Finset ℕ} (hS : S ⊆ upto Q)
    (hs : (∑ q ∈ S, 1/(q.totient:ℝ)) ≤ B) : (S.card:ℝ) ≤ Q*B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hQ)
  rw [mul_sum]
  have h₁ : ∑ _ ∈ S, (1:ℝ) = S.card := by simp
  rw [← h₁]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hl,hu⟩ := (mem_upto hQ).mp (hS hq)
  rw [← mul_div_assoc,mul_one]
  exact (one_le_div (by exact_mod_cast Nat.totient_pos.mpr hl : (0:ℝ) < q.totient)).mpr
    ((Nat.cast_le.mpr (Nat.totient_le _)).trans hu)

theorem contains_prime {I : Finset ℕ} (hq : 0 < q) (hl : s < t)
    (hn : (t-s)/(2*q.totient) ≤ primeCount I * Real.log X) :
    ∃ n ∈ I, n.Prime := by
  have ht := Nat.totient_pos.mpr hq
  have hp := sub_pos.mpr hl
  have hh : 0 < (t-s)/(2*q.totient) := by positivity
  by_contra! h
  have he : primeCount I = 0 := by
    rw [primeCount,card_eq_zero,filter_eq_empty_iff]
    exact h
  rw [he,Nat.cast_zero,zero_mul] at hn
  exact hh.not_ge hn

theorem Control.exceptional (hx : 0 < X) (h : Control X (level X η) (X^δ) B rawTheta)
    (hb : 4*B ≤ X^(-δ)*X^(1-δ)) : Exceptional X η δ := by
  obtain ⟨E,hn,hs,hh⟩ := h
  let S := (upto (level X η)).filter fun q => X^(1-δ)/q.totient < 4*E q
  have hS : S ⊆ upto (level X η) := filter_subset ..
  have hw : (∑ q ∈ S, 1/(q.totient:ℝ)) ≤ X^(-δ) := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hx (1-δ))
    rw [sum_mul]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
      hS (fun q hq _ => hn q hq)).trans hs) (by norm_num : (0:ℝ) ≤ 4)).trans hb)
    rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    rw [div_mul_eq_mul_div,one_mul]
    exact (mem_filter.mp hq).2.le
  refine ⟨S,hS,hw,exceptional_count (by unfold level; positivity) hS hw,?_⟩
  intro q hq he c hc s t hl hu ht
  have hs' := lt_of_lt_of_le (Real.rpow_pos_of_pos hx _) ht
  have hb' : 4*E q ≤ (t-s)/q.totient :=
    le_trans (le_of_not_gt (fun h => he (mem_filter.mpr ⟨hq,h⟩)))
      (div_le_div_of_nonneg_right ht (Nat.cast_nonneg _))
  have hi := long_interval hl (sub_pos.mp hs').le hu (hh q hq c hc) hb'
  exact ⟨hi,contains_prime (upto_pos hq) (sub_pos.mp hs') hi⟩

/-- Almost all moduli in the entire range, with power savings for the exceptions. -/
theorem almost_all (hl : 0 < η) (hu : η < 1/19200) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ X : ℝ in atTop, Exceptional X η κ := by
  obtain ⟨γ,σ,hg,hs,h⟩ := raw_saving hl hu
  let δ := min γ (σ/3)
  have he : 0 < δ := by unfold δ;positivity
  have hd : δ ≤ σ/3 := min_le_right ..
  refine ⟨δ,he,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ),
    eventually_rpow_dominates 4 (show 1-σ < -δ+(1-δ) by linarith)] with X hh hx hb
  have hp := zero_lt_one.trans_le hx
  refine Control.exceptional hp (hh.mono (Real.rpow_le_rpow_of_exponent_le hx (min_le_left ..))
    le_rfl) ?_
  rwa [← Real.rpow_add hp]

end
end
end Collisions.Transfer
