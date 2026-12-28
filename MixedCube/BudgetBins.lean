module

public import MixedCube.PairConclusion
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Dyadic denominator bins using the existing divisor budget -/

namespace Collisions.Labels
open Finset Complements Graph Pairs
open scoped Classical

@[expose] public section
noncomputable section

variable {X N B b T : ℝ} {w i : ℚ} {S : Finset ℚ} {j : ℕ}

def bin (i : ℚ) := Nat.log 2 i.den

theorem dyad (i : ℚ) : (2:ℝ)^bin i ≤ i.den ∧ (i.den:ℝ) ≤ 2*2^bin i := by
  constructor
  · exact_mod_cast Nat.pow_log_le_self 2 i.den_pos.ne'
  · rw [← pow_succ']
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) i.den).le

theorem bin_mem (h : Budget X T) (hi : (i.den:ℝ) ≤ X) : bin i ∈ range ⌊T⌋₊ := by
  have he : (2^bin i:ℕ).divisors.card = bin i+1 := by
    simpa using Nat.sum_divisors_prime_pow (k := bin i) (f := fun _ => (1:ℕ)) Nat.prime_two
  have hl := h.tau (2^bin i) (by
    push_cast;exact ((dyad i).1.trans hi).trans (le_self_pow₀ h.scale (by decide)))
  rw [mem_range]
  apply Nat.le_floor
  rwa [he] at hl

def Fit (N B b : ℝ) (i : ℚ) := (i.den:ℝ)*(1+N*|b-i|) ≤ B

theorem bin_size (hn : 0 < N) (hb : 0 < B) (hw : Fit N B b w)
    (h : ∀ i ∈ S, Fit N B b i ∧ w.den ≤ i.den ∧ i ≠ w ∧ bin i = j) :
    (S.card:ℝ) ≤ 12*B*2^j/N := by
  let V := (2:ℝ)^j
  have hv : 0 < V := by unfold V;positivity
  have hd (i : ℚ) (hi : i ∈ S) : V ≤ i.den ∧ (i.den:ℝ) ≤ 2*V := by
    unfold V
    rw [← (h i hi).2.2.2];exact dyad i
  have hh (i : ℚ) (hi : i ∈ S) : |b-i| ≤ B/(N*V) := by
    rw [le_div_iff₀ (by positivity)]
    have he := (h i hi).1
    unfold Fit at he
    linarith [mul_le_mul_of_nonneg_left (hd i hi).1 (by positivity : 0 ≤ N*|b-i|),
      Nat.cast_nonneg (α := ℝ) i.den]
  by_cases he : S.Nonempty
  · obtain ⟨i,hi⟩ := he
    have hu : N ≤ 2*B*(2*V) := by
      by_contra! hlt
      obtain ⟨h1,h2,h3,_⟩ := h i hi
      exact h3 (rat_close hn hlt ⟨(hd _ hi).2,h1⟩ ⟨(Nat.cast_le.mpr h2).trans (hd _ hi).2,hw⟩)
    refine (packing (fun x : ℚ => (x:ℝ)) (by positivity : 0 < 1/(2*V)^2)
      (by positivity : 0 ≤ 2*(B/(N*V))) ?_ ?_).trans ?_
    · intro a ha c hc
      linarith [(abs_le.mp (hh _ ha)).1,(abs_le.mp (hh _ hc)).2]
    · intro a ha c hc hne
      rw [div_le_iff₀ (by positivity),sq]
      by_contra! hlt
      exact hne (rat_gap ((mul_le_mul
        (mul_le_mul_of_nonneg_left (hd _ ha).2 (abs_nonneg _))
        (hd _ hc).2 (by positivity) (by positivity)).trans_lt (by rwa [mul_assoc])))
    · change _ ≤ 12*B*V/N
      field_simp
      linarith
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero];positivity

end
end
end Collisions.Labels
