module

public import MixedCube.RightDensity
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The next neighbour and a harmonic estimate for disjoint gaps -/

namespace Collisions.Graph
open Finset Complements Complements.Rows
open scoped Classical

@[expose] public section
noncomputable section

variable {S : Finset ℤ} {r y z : ℤ} {M R : ℝ}

def gap (S : Finset ℤ) (r : ℤ) : ℤ :=
  if h : (S.filter (r < ·)).Nonempty then (S.filter (r < ·)).min' h - r else 0

theorem gap_le (hy : y ∈ S) (hr : r < y) :
    0 < gap S r ∧ r+gap S r ∈ S ∧ r+gap S r ≤ y := by
  let A := S.filter (r < ·)
  have he : y ∈ A := mem_filter.mpr ⟨hy,hr⟩
  have hh : A.Nonempty := ⟨y,he⟩
  have ht := mem_filter.mp (A.min'_mem hh)
  rw [gap,dite_eq_left hh,add_sub_cancel]
  exact ⟨sub_pos.mpr ht.2,ht.1,A.min'_le _ he⟩

theorem nonneg_gap (S : Finset ℤ) (r : ℤ) : 0 ≤ gap S r := by
  unfold gap
  split
  · exact (sub_pos.mpr (mem_filter.mp (min'_mem _ _)).2).le
  · exact le_rfl

theorem Rich.next (h : Rich M R S r) (hr : 0 < R) (hm : 100000*R ≤ M) :
    0 < gap S r ∧ r+gap S r ∈ S ∧ (gap S r:ℝ) ≤ 100000*R := by
  obtain ⟨y,hy⟩ := card_pos.mp (by exact_mod_cast
    (by positivity : 0 < 100000*R/(2000*R)).trans_le (h _ le_rfl hm))
  obtain ⟨hi,hj,hk⟩ := mem_ahead.mp hy
  obtain ⟨hp,he,hb⟩ := gap_le hi hj
  refine ⟨hp,he,le_trans ?_ hk⟩
  exact_mod_cast (show gap S r ≤ y-r by omega)

theorem harmonic_int (hm : 1 ≤ M) (h : ∀ i ∈ S, 0 < i ∧ (i:ℝ) ≤ M) :
    ∑ i ∈ S, (i:ℝ)⁻¹ ≤ 1 + Real.log M := by
  have ht : ∑ i ∈ Icc 1 ⌊M⌋₊, (i:ℝ)⁻¹ ≤ 1+Real.log M := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
      harmonic_floor_le_one_add_log M hm
  refine le_trans (sum_le_sum_of_injOn Int.toNat ?_ ?_ ?_ (fun _ _ _ => by positivity)) ht
  · intro i hi j hj he
    have := (h i hi).1
    have := (h j hj).1
    omega
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hp,hb⟩ := h i hi
    refine mem_Icc.mpr ⟨by omega,Nat.le_floor ?_⟩
    rwa [← Int.cast_natCast,Int.toNat_of_nonneg hp.le]
  · intro i hi
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (h i hi).1.le]

def segment (S : Finset ℤ) (y r : ℤ) :=
  Ioc (y-r-gap S r) (y-r)

theorem segments_disjoint (S : Finset ℤ) (y : ℤ) :
    (↑(S.filter (· < y)) : Set ℤ).PairwiseDisjoint (segment S y) := by
  intro i hi j hj hn
  apply disjoint_left.mpr
  intro z h1 h2
  obtain ⟨h1,h1'⟩ := mem_Ioc.mp h1
  obtain ⟨h2,h2'⟩ := mem_Ioc.mp h2
  rcases lt_or_gt_of_ne hn with hl | hl
  · have := (gap_le (mem_filter.mp hj).1 hl).2.2
    omega
  · have := (gap_le (mem_filter.mp hi).1 hl).2.2
    omega

theorem segment_cost (hy : y ∈ S) (hr : r < y) :
    (gap S r:ℝ)/((y:ℝ)-r) ≤ ∑ j ∈ segment S y r, (j:ℝ)⁻¹ := by
  have he := gap_le hy hr
  have hc : ((segment S y r).card:ℝ) = gap S r := by
    rw [segment,Int.card_Ioc,sub_sub_cancel,← Int.cast_natCast,Int.toNat_of_nonneg he.1.le]
  calc
    _ = ∑ _j ∈ segment S y r, ((y:ℝ)-r)⁻¹ := by rw [sum_const,nsmul_eq_mul,hc,div_eq_mul_inv]
    _ ≤ _ := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hj
      have hp : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      exact inv_anti₀ hp (by exact_mod_cast hu)

theorem to_fixed (hy : y ∈ S) (hm : 1 ≤ M) (h : ∀ i ∈ S, |(i:ℝ)| ≤ 4*M) :
    ∑ i ∈ S with i < y, (gap S i:ℝ)/((y:ℝ)-i) ≤ 1+Real.log (8*M) := by
  refine (sum_le_sum (s := S.filter (· < y)) fun i hi =>
    segment_cost hy (mem_filter.mp hi).2).trans ?_
  rw [← sum_biUnion (segments_disjoint S y)]
  refine harmonic_int (by linarith) ?_
  intro z hz
  obtain ⟨r,hr,hz⟩ := mem_biUnion.mp hz
  have ht := (gap_le hy (mem_filter.mp hr).2).2.2
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hz
  have hh : (z:ℝ) ≤ (y:ℝ)-r := by exact_mod_cast hu
  exact ⟨by omega,by linarith [(abs_le.mp (h r (mem_filter.mp hr).1)).1,(abs_le.mp (h y hy)).2]⟩

end
end
end Collisions.Graph
