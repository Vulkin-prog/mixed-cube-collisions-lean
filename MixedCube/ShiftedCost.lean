module

public import MixedCube.ShiftedWave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Square summation of a rationally shifted spectrum -/

namespace Collisions.Mass
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter MeasureTheory Separate Peaks Shifts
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

variable [NeZero p] [NeZero q] {ν : ZMod q} {ω : ZMod p}

theorem ft_count (h : ∀ x, ‖F x‖ ≤ C) :
    two univ (fun ω => ‖ft F ω‖) ≤ C := by
  refine two_bound ((norm_nonneg _).trans (h 0)) ?_
  rw [Spectrum.parseval]
  exact (expect_le_expect fun x _ => pow_le_pow_left₀ (norm_nonneg _) (h x) 2).trans_eq
    (Fintype.expect_const _)

theorem kernel_gap (ht : 1 ≤ T) (ν : ZMod q) (G : ZMod p → ℂ) (ω : ZMod p) :
    ‖ft G ω‖ ≤ Peaks.kernel T (frac ν) ω *
      (‖ft G ω‖ + p/T * ‖ft (diffAt ν G) ω‖) := by
  have hh := zero_lt_one.trans_le ht
  have hd : 0 ≤ distZ (frac ω - frac ν) := abs_nonneg _
  rw [Peaks.kernel,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_add,mul_add,
    ← mul_assoc T ((p:ℝ)/T),mul_div_cancel₀ _ hh.ne']
  nlinarith only [mul_le_mul_of_nonneg_right (diff_gap ν G ω) (Nat.cast_nonneg (α := ℝ) p)]

theorem shifted_cost (hx : 0 < X) (hp : (p:ℝ) ≤ 8000*X) (ht : 1 ≤ T)
    (hf : Sample X C (T/X) 1 F) (ν : ZMod q) :
    Separate.cost (shifted ν F) ≤ 40000*C*√T := by
  have he : F 0 = 0 := not_ne_iff.mp fun hn => by
    have := (hf.support 0 hn).1
    simp at this
    linarith
  have hC := (norm_nonneg _).trans (hf.simple 0)
  have hh := zero_lt_one.trans_le ht
  have hk : two univ (Peaks.kernel T (frac ν) : ZMod p → ℝ) ≤ 4*√T := by
    refine two_bound (by positivity) ((kernel_sq ht (frac ν) p).trans_eq ?_)
    rw [mul_pow,Real.sq_sqrt hh.le]
    ring
  let G := shifted ν F
  have h₁ : ∀ x, ‖G x‖ ≤ C := by
    intro x
    rw [show G = shifted ν F from rfl,shifted,norm_mul,wave_norm,one_mul]
    exact hf.simple x
  have h₂ : ∀ x, ‖diffAt ν G x‖ ≤ C * (T/X) := by
    intro x
    rw [show G = shifted ν F from rfl,shifted_diff he]
    simpa only [Separate.step,pow_one] using hf.control 1 le_rfl x
  refine (sum_le_sum fun ω _ => kernel_gap ht ν G ω).trans ((two_cauchy _ _ _).trans ?_)
  refine (mul_le_mul hk (two_add _ (fun ω => ‖ft G ω‖)
    (fun ω => p/T*‖ft (diffAt ν G) ω‖)) (two_nn ..) (by positivity)).trans ?_
  rw [two_const (show 0 ≤ (p:ℝ)/T by positivity)]
  refine (mul_le_mul_of_nonneg_left (add_le_add (ft_count h₁)
    (mul_le_mul (div_le_div_of_nonneg_right hp hh.le) (ft_count h₂) (two_nn ..)
      (by positivity))) (by positivity : 0 ≤ 4*√T)).trans ?_
  rw [show 8000*X/T*(C*(T/X)) = 8000*C by field_simp]
  nlinarith only [mul_nonneg hC (Real.sqrt_nonneg T)]

end
end
end Collisions.Mass
