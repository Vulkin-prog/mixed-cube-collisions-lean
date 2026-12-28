module

public import MixedCube.LayerStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A shared factor for every sufficiently large subset -/

namespace Collisions.Layers
open Finset Real Complements Model
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate

variable {ι α : Type*} {m R u v n q p j d : ℕ} {a D B M : ℝ} {S : Finset ι}
    {T : Finset α} {g : α → ℝ} {f : ι → α → ℝ}
    {k : ι → ℕ} {A : Finset (Finset ι)} {w : ι → ℕ → ℝ}

variable [Fintype ι]


def family (ι : Type*) [Fintype ι] (m : ℕ) :=
  (univ.filter (fun S : Finset ι => m ≤ #S)).toList

theorem mem_family : S ∈ family ι m ↔ m ≤ #S := by simp [family]

theorem length_family (ι : Type*) [Fintype ι] (m : ℕ) :
    (family ι m).length ≤ 2 ^ Fintype.card ι := by
  rw [family,length_toList,← Fintype.card_finset]
  exact card_le_univ _

theorem Repeated.in_tables (h : Repeated m k) (hr : 1 ≤ R)
    (hk : ∀ i, 0 < k i) (hu : ∀ i, k i ≤ R) :
    k ∈ tables R (family ι m) := by
  induction ht : ∑ i, k i using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    by_cases he : ∀ i, k i = 1
    · rw [show k = fun _ => 1 from funext he]
      exact start_table hr _
    push Not at he
    obtain ⟨i,hi⟩ := he
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hi
    have hl := mem_layer.mpr hd
    have hm : m ≤ #(layer k p) := by
      simpa only [pow_one] using h p hp 1 Nat.one_pos (by rw [pow_one]; exact ⟨i,hl⟩)
    have hlt : ∑ j, strip p k j < n := by
      rw [← ht]
      refine sum_lt_sum (fun j _ => strip_le p k j) ⟨i,mem_univ _,?_⟩
      rw [strip,ite_eq_left hd]
      exact Nat.div_lt_self (hk i) hp.one_lt
    have hs := strip_pos hp.pos hk
    have ht' := ih _ hlt (h.peeled hp) hs (fun j => (strip_le _ _ _).trans (hu _)) rfl
    have hc : strip p k i * p ≤ R := by rw [strip,ite_eq_left hd,Nat.div_mul_cancel hd];exact hu _
    exact (recover p k) ▸ insert_table ht' (mem_family.mpr hm) hp.pos hl (hs i) hc

theorem family_bound (hr : 1 ≤ R) (hm : 0 < m) (hd : DivisorBound R D) (hD : 1 ≤ D)
    (hM : 0 ≤ M) (h : Budget R m w M) :
    (∑ k ∈ tables R (family ι m), ∏ i, w i (k i))^m ≤
      (D^(2^Fintype.card ι) * M) ^ Fintype.card ι := by
  refine (table_bound hr hm hd hD _ (fun S hs => mem_family.mp hs) h).trans ?_
  have hd' := zero_le_one.trans hD
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hD (length_family ι m)) hM) _

end
end
end Collisions.Layers
