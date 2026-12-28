module

public import MixedCube.SignedPrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Averaging a reciprocal frequency over the unit group -/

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


def selected (m : ℕ) (h : ℤ) (a : ZMod m) :=
  if activate m h a then price m h else 0

def allowance (m : ℕ) (L : ℝ) := 2*m.divisors.card*harmonicMass (cap m L)

theorem allowance_nn (m : ℕ) (L : ℝ) : 0 ≤ allowance m L :=
  mul_nonneg (by positivity) (harmonic_nn _)

theorem images_sum (a : ZMod m) (L : ℝ) :
    ∑ i ∈ retained m L, (images i a).card * |(i:ℝ)|⁻¹ ≤ 2*harmonicMass (cap m L) := by
  refine (sum_le_sum (fun i _ => images_point i a)).trans ?_
  rw [← mul_sum]
  have hh := signed_sum (unitMass_nn (index a)) m L
  have hp := index_pos a
  exact (mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_left (multiple_total hp _) (by norm_num))) (Nat.cast_nonneg _)).trans_eq
    (by field_simp)

theorem orbit_total (a : ZMod m) (L : ℝ) :
    ∑ v : (ZMod m)ˣ, ∑ i ∈ retained m L, selected m i (v.val*a) ≤
      (m.totient:ℝ)*allowance m L := by
  have he (i : ℤ) : ∑ v : (ZMod m)ˣ, selected m i (v.val*a) =
      m * ((images i a).card * |(i:ℝ)|⁻¹) := by
    simp only [selected,← sum_filter,sum_const,nsmul_eq_mul,images,price_eq]
    ring
  rw [sum_comm]
  simp_rw [he,← mul_sum]
  have hh := FreeNumerator.phi_ratio (NeZero.pos m)
  have hc : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
  refine (mul_le_mul_of_nonneg_left (images_sum a L) (Nat.cast_nonneg _)).trans ?_
  exact (mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hh)
    (mul_nonneg (by norm_num) (harmonic_nn (cap m L)) : 0 ≤ 2*harmonicMass _)).trans_eq
      (by unfold allowance;ring)

def stable (R : Finset (Residue m)) :=
  ∀ v : (ZMod m)ˣ, ∀ a ∈ R, v.val • a ∈ R

omit [NeZero m] in
theorem stable.reindex (hr : stable R₀) (v : (ZMod m)ˣ) (G : Residue m → ℝ) :
    ∑ a ∈ R₀, G (v.val • a) = ∑ a ∈ R₀, G a := by
  have he (x : Residue m) : (v⁻¹).val • (v.val • x) = x := by simp [← mul_smul,← Units.val_mul]
  refine sum_nbij (fun a => v.val • a) (hr v) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ hab
    exact (he _).symm.trans ((congrArg (fun z => (v⁻¹).val • z) hab).trans (he _))
  intro a ha
  exact ⟨_,hr v⁻¹ _ ha,by simp [← mul_smul,← Units.val_mul]⟩

end
end
end Collisions.Determinant
