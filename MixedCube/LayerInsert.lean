module

public import MixedCube.LayerTables
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Inserting all occurrences of a prime in a single subset of positions -/

namespace Collisions.Layers
open Finset Real Complements Model
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate

variable {ι α : Type*} {m R u v n q p j d : ℕ} {a D B M : ℝ} {S : Finset ι}
    {T : Finset α} {g : α → ℝ} {f : ι → α → ℝ}
    {k : ι → ℕ} {A : Finset (Finset ι)} {w : ι → ℕ → ℝ}


variable {L : List (Finset ι)}

variable [Fintype ι]

theorem start_table (hr : 1 ≤ R) (L : List (Finset ι)) : (fun _ => 1) ∈ tables R L := by
  induction L with
  | nil => exact mem_singleton_self _
  | cons S L ih =>
    rw [tables]
    exact mem_image.mpr ⟨(_,1),mem_product.mpr ⟨ih,mem_Icc.mpr ⟨le_rfl,hr⟩⟩,
      by funext i; simp [attachLayer]⟩

omit [Fintype ι] in
theorem layer_id (S : Finset ι) (k : ι → ℕ) (u v : ℕ) :
    attachLayer S v (attachLayer S u k) = attachLayer S (u*v) k := by
  funext i
  simp only [attachLayer]
  split <;> simp [mul_assoc]

omit [Fintype ι] in
theorem layer_comm (S T : Finset ι) (k : ι → ℕ) (u v : ℕ) :
    attachLayer S v (attachLayer T u k) = attachLayer T u (attachLayer S v k) := by
  funext i
  simp only [attachLayer]
  split_ifs <;> ring

omit [Fintype ι] in
theorem layer_mono (k : ι → ℕ) (S : Finset ι) (hu : 0 < u) (i : ι) :
    k i ≤ attachLayer S u k i := by
  unfold attachLayer
  split
  · exact Nat.le_mul_of_pos_right _ hu
  exact le_rfl

theorem insert_table (hk : k ∈ tables R L) (hs : S ∈ L) (hp : 0 < p)
    {i : ι} (hi : i ∈ S) (ht : 0 < k i) (hu : k i*p ≤ R) :
    attachLayer S p k ∈ tables R L := by
  induction L generalizing k with
  | nil => simp at hs
  | cons T L ih =>
    rw [tables] at hk ⊢
    obtain ⟨⟨k,d⟩,hkd,rfl⟩ := mem_image.mp hk
    obtain ⟨hkL,hd⟩ := mem_product.mp hkd
    have hd' := (mem_Icc.mp hd).1
    change 0 < attachLayer T d k i at ht
    change attachLayer T d k i*p ≤ R at hu
    change attachLayer S p (attachLayer T d k) ∈ _
    rcases List.mem_cons.mp hs with hh|hs
    · subst T
      rw [attachLayer,ite_eq_left hi] at hu ht
      rw [layer_id]
      have hkp := Nat.pos_of_mul_pos_right ht
      have hh := Nat.mul_le_mul_right p (Nat.le_mul_of_pos_left d hkp)
      exact mem_image.mpr ⟨(k,d*p),mem_product.mpr ⟨hkL,mem_Icc.mpr
        ⟨Nat.mul_pos hd' hp,hh.trans hu⟩⟩,rfl⟩
    rw [layer_comm]
    have he : 0 < k i := by
      unfold attachLayer at ht
      split at ht
      · exact Nat.pos_of_mul_pos_right ht
      exact ht
    exact mem_image.mpr ⟨(_,d),mem_product.mpr ⟨ih hkL hs he
      ((Nat.mul_le_mul_right _ (layer_mono _ _ hd' _)).trans hu),hd⟩,rfl⟩

end
end
end Collisions.Layers
