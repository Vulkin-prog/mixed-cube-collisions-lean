module

public import MixedCube.TrConv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A disjoint mesh on each dyad, including the factor one -/

namespace Collisions.Transfer
open Finset Real Filter Progressions
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open FreeNumerator (Segment Logs Scale box upto cover cover_mem cover_pos mem_box mem_upto card_box dyads)
open FreeNumerator.HB (Fn ones ones_at)
open FreeNumerator.Conduct (chiDelta)
open Complements.Central (tau Cover in_box)
open PrimeVariance (DC)
variable {ι κ : Type*} {S : Finset ι} {I J R₀ : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z μ η γ ρ σ τ₀ u v : ℝ}
    {q r c d a b i j k l m n p e h o : ℕ} {a₁ a₂ : ℤ}
    {f g f₁ f₂ g₁ g₂ : Fn} {α β : ℕ → ℂ}
    {T T₁ T₂ : Test} {w w' : ℝ × ℕ} {χ : DC q}

def bins (X : ℝ) (h : ℕ) := dyads X ×ˢ range (2*h+1)
def bucket (h : ℕ) (M : ℝ) (n : ℕ) := ⌊(h:ℝ)*n/M⌋₊
def cell (h : ℕ) (w : ℝ × ℕ) := (box w.1).filter fun n => bucket h w.1 n = w.2
def scale (w : ℝ × ℕ) := max 1 w.1
def top (h : ℕ) (w : ℝ × ℕ) := ((w.2:ℝ)+1)*w.1/h

theorem bin_pos (hw : w ∈ bins X h) : 0 < w.1 :=
  lt_of_lt_of_le (by norm_num) (FreeNumerator.HB.dyad_lower (mem_product.mp hw).1)

theorem one_scale (w : ℝ × ℕ) : 1 ≤ scale w := le_max_left ..

theorem cell_pos (hn : n ∈ cell h w) : 0 < n := in_box (mem_filter.mp hn).1

theorem bucket_mono (hm : 0 < M) (h : ℕ) : Monotone (bucket h M) := by
  intro i j hij
  unfold bucket
  exact Nat.floor_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (by positivity)) hm.le)

theorem cell_between (hw : w ∈ bins X h) : Segment w.1 (cell h w) := by
  refine ⟨filter_subset ..,fun i hi j hj k hu hv => ?_⟩
  have hm := bucket_mono (bin_pos hw) h
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  obtain ⟨hj,he'⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨(Segment.all _).between i hi j hj k hu hv,
    le_antisymm ((hm hv).trans he'.le) (he.ge.trans (hm hu))⟩

theorem cell_unique (hw : w ∈ bins X h) (hw' : w' ∈ bins X h)
    (hi : n ∈ cell h w) (hj : n ∈ cell h w') : w = w' := by
  have hh := FreeNumerator.HB.dyad_eq (mem_product.mp hw).1 (mem_product.mp hw').1
    (mem_filter.mp hi).1 (mem_filter.mp hj).1
  apply Prod.ext hh
  rw [← (mem_filter.mp hi).2,← (mem_filter.mp hj).2,hh]

theorem cell_exists (h : ℕ) (hp : 0 < n) (hn : (n:ℝ) ≤ X) :
    ∃ w ∈ bins X h, n ∈ cell h w := by
  obtain ⟨M,hm,hi⟩ := cover_mem hp le_rfl hn
  have hh := (mem_filter.mp hm).1
  have hx : 0 < M := lt_of_lt_of_le (by norm_num) (FreeNumerator.HB.dyad_lower hh)
  refine ⟨(M,bucket h M n),mem_product.mpr ⟨hh,mem_range.mpr (Nat.lt_succ_of_le ?_)⟩,
    mem_filter.mpr ⟨hi,rfl⟩⟩
  apply Nat.floor_le_of_le
  rw [div_le_iff₀ hx,Nat.cast_mul,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left ((mem_box hx.le).mp hi).2 (by positivity : 0 ≤ (h:ℝ))).trans_eq
    (by ring)

end
end
end Collisions.Transfer
