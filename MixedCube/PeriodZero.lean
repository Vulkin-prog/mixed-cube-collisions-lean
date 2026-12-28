module

public import MixedCube.ConvolutionPeriod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # An exact vanishing average on two coprime periods -/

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

theorem period_sum (h : k < q) (hv : ∑ z, v z = 0) (n : ℕ) :
    (𝔼 i : ZMod q, v (n + (k:ZMod q)*i)) = 0 := by
  have he : (k:ZMod q) ≠ 0 := by
    intro ht
    have := ZMod.val_natCast_of_lt h
    rw [ht,ZMod.val_zero] at this
    exact NeZero.ne k this.symm
  have hz : (𝔼 i, v i) = 0 := by rw [Fintype.expect_eq_sum_div_card,hv,zero_div]
  exact (Fintype.expect_equiv ((Equiv.mulLeft₀ _ he).trans (Equiv.addLeft (n:ZMod q)))
    _ v fun _ => rfl).trans hz

def joint (p : ℕ) (w : ZMod k → ℂ) (v : ZMod q → ℂ) (x : ZMod p) :=
  w x.val * v x.val

theorem joint_zero (h : k < q) (hv : ∑ z, v z = 0) (hp : 2*(k*q) ≤ p)
    (w : ZMod k → ℂ) (hx : 2*x.val < p) :
    (𝔼 i : ZMod q, joint p w v (x+((k*i.val:ℕ):ZMod p))) = 0 := by
  have he (i : ZMod q) :
      joint p w v (x+((k*i.val:ℕ):ZMod p)) = w x.val * v (x.val + (k:ZMod q)*i) := by
    have hi := Nat.mul_le_mul_left k i.val_lt.le
    have ht : k*i.val < p := by omega
    rw [joint,ZMod.val_add_of_lt (by rw [ZMod.val_natCast_of_lt ht];omega),
      ZMod.val_natCast_of_lt ht]
    simp
  simp_rw [he,← mul_expect,period_sum h hv,mul_zero]

omit [NeZero p] in
theorem slow_shift (hd : ∀ x, ‖F (x+1)-F x‖ ≤ H) (l : ℕ) (x : ZMod p) :
    ‖F (x+l)-F x‖ ≤ l*H := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.cast_succ,Nat.cast_succ,← add_assoc,add_mul,one_mul,add_comm _ H]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (F (x+l)) _).trans (add_le_add (hd _) ih)

end
end
end Collisions.ModelBound
