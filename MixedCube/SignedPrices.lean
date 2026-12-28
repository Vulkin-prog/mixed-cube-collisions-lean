module

public import MixedCube.UnitMultiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Harmonic bounds for the signed nonzero modes -/

namespace Collisions.Determinant
open Finset Real Filter Complements Plane Columns Sampling.Cubes Peaks
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable {q g e c r₀ : ℕ} {u t s D₀ : ℤ} {T A C K₀ E ρ Z I P : ℝ} {β α w v : Point}

variable {G : Finset Gate} {b₁ : Gate} {Ω : Finset Point} {ω : Point → Point} {Q : Quad p}

variable {C₀ F : Tube} {b₂ : Gate} {δ₁ : ℤ}

variable {f : ℝ} {a₁ a₂ : ℝ} {i : Fin F.levels}

variable [NeZero m] {R₀ : Finset (Residue m)} {I₀ : Finset ℤ}
  {j₀ : ZMod m} {τ : Residue m} {v₀ : (ZMod m)ˣ}


def retained (m : ℕ) (L : ℝ) := (Plane.axis (m*L^25)).erase 0

def cap (m : ℕ) (L : ℝ) := ⌊m*L^25⌋₊

def freq (m : ℕ) (h : ℤ) := (h:ℝ) / m

def price (m : ℕ) (h : ℤ) := |freq m h|⁻¹

theorem price_nn (m : ℕ) (h : ℤ) : 0 ≤ price m h := by unfold price;positivity

theorem price_eq (m : ℕ) (h : ℤ) : price m h = m * |(h:ℝ)|⁻¹ := by
  rw [price,freq,abs_div,Nat.abs_cast,inv_div,div_eq_mul_inv]

theorem mem_retained {m : ℕ} : h ∈ retained m L ↔ h ≠ 0 ∧ |(h:ℝ)| ≤ m*L^25 := by
  rw [retained,mem_erase,mem_axis]

theorem interval_range {m : ℕ} (hh : h ∈ retained m L) :
    h.natAbs ∈ Icc 1 (cap m L) := by
  obtain ⟨hl,hu⟩ := mem_retained.mp hh
  exact mem_Icc.mpr ⟨Int.natAbs_pos.mpr hl,Nat.le_floor (by simpa using hu)⟩

theorem signed_sum {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (m : ℕ) (L : ℝ) :
    ∑ i ∈ retained m L, f i.natAbs ≤ 2*∑ i ∈ Icc 1 (cap m L), f i := by
  have hh (S : Finset ℤ) (hs : S ⊆ retained m L)
      (hx : (∀ i ∈ S, 0 ≤ i) ∨ ∀ i ∈ S, i < 0) :
      ∑ i ∈ S, f i.natAbs ≤ ∑ i ∈ Icc 1 (cap m L), f i := by
    have hi : Set.InjOn Int.natAbs S := by
      intro i h j k e
      rcases hx with hx|hx <;> have := hx i h <;> have := hx j k <;> omega
    rw [← sum_image hi]
    exact sum_le_sum_of_subset_of_nonneg
      (image_subset_iff.mpr (fun _ hi => interval_range (hs hi))) (fun _ _ _ => hf _)
  rw [← sum_filter_add_sum_filter_not (retained m L) (fun i => 0 ≤ i),two_mul]
  exact add_le_add (hh _ (filter_subset _ _) (Or.inl (fun _ h => (mem_filter.mp h).2)))
    (hh _ (filter_subset _ _) (Or.inr (fun _ h => lt_of_not_ge (mem_filter.mp h).2)))

theorem prices (m : ℕ) (L : ℝ) :
    ∑ i ∈ retained m L, price m i ≤ 2*m*harmonicMass (cap m L) := by
  have hh := signed_sum (f := fun i => (i:ℝ)⁻¹) (fun _ => by positivity) m L
  simp_rw [price_eq,← mul_sum]
  simpa [harmonicMass, mul_left_comm,mul_assoc,mul_comm] using
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) m)

end
end
end Collisions.Determinant
