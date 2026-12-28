module

public import KloostermanComplements.Popularity
public import MixedCube.DivisorLoss
public import MixedCube.Spacing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Double counting nonzero differences and sieving their multiples -/

namespace Collisions.Recurrence
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {M K X T : ℝ} {s A B : Finset ℤ}

def overlap (s : Finset ℤ) (j : ℤ) := ((repeated s j).card:ℝ)

/-- The diagonal is left out of the averaging argument. -/
theorem mass (ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → i-j ∈ A) :
    (s.card:ℝ)^2-s.card ≤ ∑ j ∈ A, overlap s j := by
  let f (z : ℤ × ℤ) := z.1-z.2
  have he := card_eq_sum_card_fiberwise (s := s.offDiag) (t := A) (f := f)
    (fun z hz => by
      obtain ⟨hi,hj,hn⟩ := mem_offDiag.mp hz
      exact ha _ hi _ hj hn)
  have hc : (s.card:ℝ)^2-s.card = s.offDiag.card := by
    rw [offDiag_card,Nat.cast_sub (by nlinarith : s.card ≤ s.card*s.card),Nat.cast_mul,sq]
  rw [hc,he,Nat.cast_sum]
  refine sum_le_sum fun j _ => Nat.cast_le.mpr ?_
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · rintro ⟨x,y⟩ hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    change x-y = j at he
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hz
    exact mem_filter.mpr ⟨hy,by rw [← he];simpa using hx⟩
  · rintro ⟨x,y⟩ h1 ⟨a,b⟩ h2 he
    have hh : x-y = j := (mem_filter.mp h1).2
    have hg : a-b = j := (mem_filter.mp h2).2
    change y = b at he
    exact Prod.ext (by dsimp;omega) he

def multiples (B : Finset ℤ) (j : ℤ) := B.filter fun u => j ∣ u

theorem divisor_sum (A : Finset ℤ) (h : Budget X T)
    (hb : ∀ u ∈ B, u ≠ 0 ∧ |(u:ℝ)| ≤ X^20) :
    (∑ j ∈ A, ((multiples B j).card:ℝ)) ≤ B.card*(2*T) := by
  have hc (j : ℤ) : ((multiples B j).card:ℝ) = ∑ u ∈ B, if j ∣ u then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp [multiples]
  simp_rw [hc]
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => 2*T) ?_).trans_eq (by simp)
  intro u hu
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have ht := (hb _ hu).2
  rw [← Int.cast_abs,← Int.natCast_natAbs] at ht
  exact (Nat.cast_le.mpr (card_le_card (fun i hi =>
    (FreeNumerator.mem_signs (hb u hu).1).mpr (mem_filter.mp hi).2))).trans
      (FreeNumerator.card_signs (h.tau u.natAbs ht))

/-- If every popular difference gives distinct small multiples, the sum of
the multiplicities is controlled directly, without selecting a dyadic class. -/
theorem charge (ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → i-j ∈ A)
    (h : Budget X T) (hk : 0 < K) (hb : ∀ u ∈ B, u ≠ 0 ∧ |(u:ℝ)| ≤ X^20)
    (hf : ∀ j ∈ A, K ≤ overlap s j →
      ∀ k : ℕ, (k:ℝ) ≤ overlap s j/K → k ≤ (multiples B j).card) :
    (s.card:ℝ)^2-s.card ≤ A.card*K + K*(B.card*(2*T)) := by
  have hh (j : ℤ) (hj : j ∈ A) : overlap s j ≤ K + K*(multiples B j).card := by
    rcases le_total (overlap s j) K with hl|hl
    · exact hl.trans (le_add_of_nonneg_right (by positivity))
    have hr := Nat.lt_floor_add_one (overlap s j/K)
    have hpos := div_nonneg (hk.le.trans hl) hk.le
    have ht := Nat.cast_le (α := ℝ) |>.mpr (hf j hj hl _ (Nat.floor_le hpos))
    have hu := (div_lt_iff₀ hk).mp hr
    linarith [mul_le_mul_of_nonneg_left ht hk.le]
  refine (mass ha).trans ((sum_le_sum hh).trans ?_)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (divisor_sum A h hb) hk.le)

end
end
end Collisions.Recurrence
