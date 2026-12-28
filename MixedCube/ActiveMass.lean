module

public import MixedCube.OrbitBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Summing weighted mode densities with the active classes intact -/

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


def sliceMass (E : Finset (Residue m)) (h : ℤ) (b : Residue m) :=
  ((E.filter (fun a => activate m h (dot b a))).card:ℝ)/(m:ℝ)^2

omit [NeZero m] in
theorem mass_nn (E : Finset (Residue m)) (h : ℤ) (b : Residue m) :
    0 ≤ sliceMass E h b := by unfold sliceMass;positivity

theorem stable.units (hr : stable R₀) (L : ℝ) (b : Residue m) :
    (∑ a ∈ R₀, ∑ i ∈ retained m L, selected m i (dot b a)) ≤
      R₀.card * allowance m L := by
  let V (a : Residue m) := ∑ i ∈ retained m L, selected m i (dot b a)
  have he (v : (ZMod m)ˣ) : ∑ a ∈ R₀, V (v.val • a) = ∑ a ∈ R₀, V a :=
    hr.reindex v V
  have hh (a : Residue m) : ∑ v : (ZMod m)ˣ, V (v.val • a) ≤
      (m.totient:ℝ)*allowance m L := by
    have hu (v : (ZMod m)ˣ) : dot b (v.val • a) = v.val * dot b a := by simp [dot];ring
    simp only [V,hu];exact orbit_total _ _
  have ht := sum_le_sum (s := R₀) (fun a _ => hh a)
  rw [sum_comm] at ht
  simp only [he,sum_const,card_univ,nsmul_eq_mul,ZMod.card_units_eq_totient] at ht
  have hc : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
  rw [mul_left_comm (R₀.card:ℝ)] at ht
  exact (mul_le_mul_iff_right₀ hc).mp ht

theorem stable.mass (hr : stable R₀) (L : ℝ) (b : Residue m) :
    ∑ i ∈ retained m L, price m i * sliceMass R₀ i b ≤ Column.density R₀ * allowance m L := by
  have he (i : ℤ) : price m i * sliceMass R₀ i b =
      (∑ a ∈ R₀, selected m i (dot b a))/(m:ℝ)^2 := by
    simp only [selected,← sum_filter,sum_const,nsmul_eq_mul,sliceMass];ring
  simp_rw [he]
  rw [← sum_div,sum_comm,Column.density,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hr.units L b) (sq_nonneg _)

end
end
end Collisions.Determinant
