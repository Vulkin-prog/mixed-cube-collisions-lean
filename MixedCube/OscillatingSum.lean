module

public import MixedCube.SingleEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The retained nonzero modes after the unit average -/

namespace Collisions.Determinant
open Finset Real Filter Complements Plane Columns Sampling.Cubes Peaks Axes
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

variable {p₁ : ℕ} [Fact p₁.Prime]


def highCost (F : Tube) (E : Finset (Residue m)) (p₁ : ℕ) (L T : ℝ) :=
  T*F.outer^2*(gain p₁*(Column.density E * allowance m L) +
    2*m*harmonicMass (cap m L)/√(p₁:ℝ))

theorem all_prices (ht : 0 ≤ T) (hr : stable R₀) (F : Tube) (L : ℝ)
    (b : Residue m) :
    (∑ i ∈ retained m L, price m i * (T*aim p₁ F.outer (sliceMass R₀ i b))) ≤
      highCost F R₀ p₁ L T := by
  have he (i : ℤ) : price m i * (T*aim p₁ F.outer (sliceMass R₀ i b)) =
      T*F.outer^2*(gain p₁*(price m i*sliceMass R₀ i b)+price m i/√(p₁:ℝ)) := by
    unfold aim; ring
  simp_rw [he,← mul_sum]
  rw [sum_add_distrib,← mul_sum,← sum_div]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (hr.mass L b) (gain_pos _).le)
    (div_le_div_of_nonneg_right (prices _ _) (sqrt_nonneg _))) (by positivity)

theorem oscillating (rule : ModeRule L T) (ht : 0 ≤ T) (hc : Clearance F Q L p₁ m)
    (hr : stable R₀) (hs : |(s:ℝ)| ≤ F.width) (α β : Point) (c : ℕ) :
    ‖∑ i ∈ retained m L, modeSum F Q R₀ α β c s i‖ ≤ highCost F R₀ p₁ L T :=
  (norm_sum_le _ _).trans ((sum_le_sum
    (fun _ hi => single_bound rule hc hs hi R₀ α β c)).trans (all_prices ht hr _ _ _))

end
end
end Collisions.Determinant
