module

public import MixedCube.LayerWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Enlarging the denominator tuples to independent shared variables -/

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

def attachLayer (S : Finset ι) (d : ℕ) (k : ι → ℕ) (i : ι) :=
  if i ∈ S then k i * d else k i

def tables (R : ℕ) : List (Finset ι) → Finset (ι → ℕ)
  | [] => {fun _ => 1}
  | S :: L => ((tables R L) ×ˢ Icc 1 R).image (fun x => attachLayer S x.2 x.1)

theorem one_layer (h : Budget R m w M) (hm : 0 < m) (hs : m ≤ #S) (k : ι → ℕ) :
    (∑ d ∈ Icc 1 R, ∏ i, w i (attachLayer S d k i)) ≤
      ∏ i, peel R m S w i (k i) := by
  let c := ∏ i ∈ univ \ S, w i (k i)
  have he (d : ℕ) : ∏ i, w i (attachLayer S d k i) =
      c * ∏ i ∈ S, w i (k i*d) := by
    rw [← prod_sdiff (subset_univ S)]
    refine congrArg₂ (· * ·) (prod_congr rfl fun i hi => ?_) (prod_congr rfl fun i hi => ?_)
    · rw [attachLayer,ite_eq_right (mem_sdiff.mp hi).2]
    rw [attachLayer,ite_eq_left hi]
  simp_rw [he]
  rw [← mul_sum,← prod_sdiff (subset_univ S)]
  refine (mul_le_mul_of_nonneg_left (holder (f := fun i d => w i (k i*d)) hm hs
    (fun _ _ _ _ => h.nn _ _)) (prod_nonneg fun _ _ => h.nn _ _)).trans_eq ?_
  refine congrArg₂ (· * ·) (prod_congr rfl fun i hi => ?_) (prod_congr rfl fun i hi => ?_)
  · rw [peel,ite_eq_right (mem_sdiff.mp hi).2]
  rw [peel,ite_eq_left hi]

theorem table_bound (hr : 1 ≤ R) (hm : 0 < m) (hd : DivisorBound R D) (hD : 1 ≤ D)
    (L : List (Finset ι)) (hs : ∀ S ∈ L, m ≤ #S) (h : Budget R m w M) :
    (∑ k ∈ tables R L, ∏ i, w i (k i))^m ≤ (D^L.length * M) ^ Fintype.card ι := by
  induction L generalizing M w with
  | nil =>
    simp only [tables,sum_singleton,List.length_nil,pow_zero,one_mul,← prod_pow]
    rw [← card_univ,← prod_const]
    apply prod_le_prod₀ (fun i _ => pow_nonneg (h.nn i 1) m)
    exact fun i _ => (single_le_sum (f := fun k => w i k ^ m) (fun k _ =>
      pow_nonneg (h.nn i k) _) (mem_Icc.mpr ⟨le_rfl,hr⟩)).trans (h.moment i)
  | cons S L ih =>
    have hw := ih (fun s hx => hs s (List.mem_cons_of_mem _ hx)) (h.lower hm hd hD S)
    rw [List.length_cons,pow_succ,mul_assoc]
    refine le_trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => prod_nonneg fun _ _ =>
      h.nn _ _) ?_ m) hw
    rw [tables]
    refine (sum_image_le_of_nonneg (fun _ _ => prod_nonneg fun _ _ => h.nn _ _)).trans ?_
    rw [sum_product]
    exact sum_le_sum fun k _ => one_layer h hm (hs S List.mem_cons_self) k

end
end
end Collisions.Layers
