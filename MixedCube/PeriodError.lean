module

public import MixedCube.PeriodZero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Cancellation of a short period against a longer prime period -/

namespace Collisions.ModelBound
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter MeasureTheory Separate Shifts Mass Cube Rectangles
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance PrimeVariance.LargeSieve PrimeVariance.Height

variable {p R q d l r i j g k w z : ℕ} {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ} {s : Band} {f : Frequency}
    {Y : Series ι} {t u v y : ℝ} {J : ℕ} {P : Finset Frequency}

variable {τ Λ : ℕ → ℝ}

variable {γ σ u ρ : ℝ} [NeZero p] {G₁ G₂ : ZMod p → ℂ}

variable [NeZero q] [NeZero R] {χ : DirichletCharacter ℂ q}
    {v : ZMod q → ℂ} {τ₀ : ZMod R → ZMod p}

variable [NeZero k] [Fact q.Prime] {w : ZMod k → ℂ}

theorem shift_error (hf : early F) (hd : ∀ x, ‖F (x+1)-F x‖ ≤ H)
    (h : k < q) (hp : 2*(k*q) ≤ p) (hw : ∀ z, ‖w z‖ ≤ K)
    (hv : UnitBound v) (hz : ∑ z, v z = 0) :
    ‖Peaks.test (joint p w v) F‖ ≤ (k:ℝ)*q*H*K := by
  let a (i : ZMod q) : ZMod p := ((k*i.val:ℕ):ZMod p)
  let G := joint p w v
  have he (i : ZMod q) : (𝔼 x, F (x+a i)*G (x+a i)) = Peaks.test G F :=
    Fintype.expect_equiv (Equiv.addRight (a i)) _ _ fun _ => rfl
  have ht (x : ZMod p) : (𝔼 i, F x * G (x+a i)) = 0 := by
    by_cases hn : F x = 0
    · simp [hn]
    rw [← mul_expect,joint_zero h hz hp w (hf x hn),mul_zero]
  have hi : Peaks.test G F = 𝔼 i, 𝔼 x, (F (x+a i)-F x)*G (x+a i) := by
    simp_rw [sub_mul,expect_sub_distrib,he,Fintype.expect_const]
    rw [expect_comm]
    simp_rw [ht,Fintype.expect_const,sub_zero]
  change ‖Peaks.test G F‖ ≤ _
  rw [hi]
  refine (RCLike.norm_expect_le (K := ℂ)).trans
    ((expect_le_expect fun i _ => ?_).trans_eq (Fintype.expect_const _))
  refine (RCLike.norm_expect_le (K := ℂ)).trans
    ((expect_le_expect fun x _ => ?_).trans_eq (Fintype.expect_const _))
  have hg (y : ZMod p) : ‖G y‖ ≤ K := by
    rw [show G = joint p w v from rfl,joint,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hv _)).trans (hw _)
  have hc := (norm_nonneg _).trans (hd 0)
  rw [norm_mul]
  refine mul_le_mul ((slow_shift hd (k*i.val) x).trans ?_) (hg _)
    (norm_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left k i.val_lt.le) hc

end
end
end Collisions.ModelBound
