module

public import MixedCube.ClassSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Moving the smooth multiplier outside a complete translation average -/

namespace Collisions.Axes
open Finset Real Filter Complements Plane Rectangles Sampling.Cubes Sampling.Poles
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b h : ℤ} {x y z : Point}

variable {E T C A Q O α β γ : ℝ} {w : Point} {D₀ k₀ : ℤ} {b₁ b₂ : Frame p}
  {l : Fin 4 → Point} {G : Data d 4} {Ψ : Point → ℂ} {s : Finset (Frame p)}
    {t : Finset Point}

variable {ρ : Residue d} {u₁ u₂ : Residue p} {A₁ A₂ : Fin 4 → Point}
    {f₁ f₂ : Fin 4 → ℤ → ℂ} {c : ZMod p} {ω : Residue d → ℂ}

theorem freeze_one [Fintype ι] [Nonempty ι]
    (F Ψ : ι → ℂ) (z : ℂ) (hz : ‖z‖ ≤ 1) (hf : ∀ i, ‖F i‖ ≤ A)
    (hΨ : ∀ i, ‖Ψ i - z‖ ≤ E) (hv : ‖𝔼 i, F i‖ ≤ A*V) :
    ‖𝔼 i, F i * Ψ i‖ ≤ A*(V+E) := by
  have he : (𝔼 i, F i*Ψ i) = (𝔼 i, F i)*z + 𝔼 i, F i*(Ψ i-z) := by
    simp_rw [mul_sub,expect_sub_distrib,expect_mul]
    ring
  have ha := (norm_nonneg _).trans (hf (Classical.choice inferInstance))
  rw [he,mul_add]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans hv
  · refine (RCLike.norm_expect_le (K := ℂ)).trans
      ((expect_le_expect (fun i _ => ?_)).trans_eq (Fintype.expect_const _))
    rw [norm_mul]
    exact mul_le_mul (hf i) (hΨ i) (norm_nonneg _) ha

theorem freeze [Fintype ι] [Nonempty ι] (F Ψ : Point → ℂ) (δ : ι → Point) (ρ : Residue d)
    (hl : 0 ≤ L) (hz : ∀ i, size (δ i) ≤ L ∧ red d (δ i) = 0)
    (hu : ∀ x, Ψ x ≠ 0 → size x ≤ L) (hw : ∀ x, ‖Ψ x‖ ≤ 1)
    (hf : ∀ x, red d x = ρ → ‖F x‖ ≤ A)
    (hΨ : ∀ x i, ‖Ψ (x+δ i)-Ψ x‖ ≤ E)
    (hv : ∀ x, red d x = ρ → ‖𝔼 i, F (x+δ i)‖ ≤ A*V) :
    ‖∑ x ∈ slice (2*L) ρ, F x * Ψ x‖ ≤ (slice (2*L) ρ).card * (A*(V+E)) := by
  have he (i) := central_slice hl (hz i).1 (hz i).2 (fun x => F x*Ψ x)
    (fun x hx => hu x (right_ne_zero_of_mul hx)) ρ
  have ht : (∑ x ∈ slice (2*L) ρ, F x*Ψ x) =
      ∑ x ∈ slice (2*L) ρ, 𝔼 i, F (x+δ i)*Ψ (x+δ i) := by
    rw [← expect_sum_comm]
    simp_rw [he]
    rw [Fintype.expect_const]
  rw [ht]
  refine bounded_sum _ _ _ fun x hx => freeze_one _ _ (Ψ x) (hw _) (fun i =>
    hf _ ?_) (hΨ _) (hv x (slice_mem.mp hx).2)
  rw [red_add,(hz i).2,add_zero,(slice_mem.mp hx).2]

end
end
end Collisions.Axes
