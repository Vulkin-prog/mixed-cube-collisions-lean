module

public import MixedCube.ExactDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Freezing the weight before taking any powers -/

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

structure Annular (T R H : ℝ) (Ψ : Point → ℂ) : Prop where
  inner : 0 < T
  pos : 0 ≤ H
  bound : ∀ x, ‖Ψ x‖ ≤ 1
  support : ∀ x, Ψ x ≠ 0 → T ≤ size x ∧ size x ≤ R
  lip : ∀ x y, ‖Ψ x - Ψ y‖ ≤ H/T*size (x-y)

def carried (G : Data d 4) (Ψ : Point → ℂ) (B : Frame p) (x : Point) :=
  Ψ (B.apply x) * correction G B x

def change (G : Data d 4) (p : ℕ) (T H M W : ℝ) :=
  H/T*(2*M*W) + 2*π*(|ratioK G p| * (128*M^3*W/T^3))

theorem correction_unit (G : Data d 4) (B : Frame p) (x : Point) :
    ‖correction G B x‖ = 1 := additive_norm _

theorem carried_norm (G : Data d 4) (Ψ : Point → ℂ) (B : Frame p) (x : Point) :
    ‖carried G Ψ B x‖ = ‖Ψ (B.apply x)‖ := by rw [carried,norm_mul,correction_unit,mul_one]

theorem variation_product {u v w z : ℂ} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖u*v-w*z‖ ≤ ‖u-w‖+‖v-z‖ := by
  rw [show u*v-w*z = (u-w)*v+w*(v-z) by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hv)
    (mul_le_of_le_one_left (norm_nonneg _) hw)

theorem carried_change (hΨ : Annular T R H Ψ) (hf : b₁.Fits M) (hm : 0 < M)
    (hw : size (x-y) ≤ W) (G : Data d 4) :
    ‖carried G Ψ b₁ x - carried G Ψ b₁ y‖ ≤ change G p T H M W := by
  have hw' := (size_nonneg _).trans hw
  have ht := hΨ.inner
  have hu := hΨ.pos
  have hl := hΨ.lip (b₁.apply x) (b₁.apply y)
  rw [frame_sub] at hl
  have hl' := hl.trans (mul_le_mul_of_nonneg_left (hf.image hw) (by positivity))
  have hz : ‖Ψ (b₁.apply x)-Ψ (b₁.apply y)‖ ≤ change G p T H M W :=
    hl'.trans (le_add_of_nonneg_right (by positivity))
  by_cases ha : Ψ (b₁.apply x) = 0
  · simpa only [carried,ha,zero_mul,zero_sub,norm_neg,norm_mul,correction_unit,mul_one] using hz
  by_cases hb : Ψ (b₁.apply y) = 0
  · simpa only [carried,hb,zero_mul,sub_zero,norm_mul,correction_unit,mul_one] using hz
  refine (variation_product (correction_unit ..).le (hΨ.bound _)).trans (add_le_add hl' ?_)
  refine (additive_lip ..).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (drift_bound hf hm ht (hΨ.support _ ha).1
    (hΨ.support _ hb).1 hw) (abs_nonneg _)

end
end
end Collisions.Axes
