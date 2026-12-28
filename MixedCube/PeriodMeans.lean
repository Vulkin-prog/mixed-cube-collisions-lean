module

public import MixedCube.PeriodOrders
public import KloostermanComplements.PeriodicDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Moments and mean absolute values on a multiple of the period -/

namespace Collisions.Separate
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Mellin Model Filter MeasureTheory Layers Mass Peaks Shifts LocalCube
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology

variable {ι α β : Type*} {m R u v n q p j d l k : ℕ} {a D B M X Y T K H L E A C δ t y h : ℝ}
    {S : Finset ι} {W Ψ Φ : ℝ → ℂ} {f g : α → ℂ} {σ : α → α}
    {x : ZMod p} {F G : ZMod p → ℂ} {ξ : ZMod q}

variable {χ : DirichletCharacter ℂ d} {V₀ : ZMod q → ℂ} {χ₀ : Frequency} {s : Band}


variable [NeZero p] [NeZero q]

theorem period_expect {K : Type*} [AddCommGroup K] [Module ℚ≥0 K]
    (hd : q ∣ p) (V : ZMod q → K) :
    (𝔼 x, V (reduce hd x)) = 𝔼 x, V x := by
  calc
    _ = 𝔼 y, 𝔼 x, V (reduce hd x + y) := by
      refine Eq.trans (Fintype.expect_const (ι := ZMod q) _).symm (expect_congr rfl fun y _ => ?_)
      obtain ⟨z,rfl⟩ := reduce_surj hd y
      exact Fintype.expect_equiv (Equiv.subRight z) _ _ fun x => by
        change _ = V (reduce hd (x-z)+_)
        rw [map_sub,sub_add_cancel]
    _ = _ := by
      rw [expect_comm]
      refine Eq.trans (expect_congr rfl fun x _ => ?_) (Fintype.expect_const (ι := ZMod p) _)
      exact Fintype.expect_equiv (Equiv.addLeft (reduce hd x)) _ _ fun _ => rfl

theorem period_moment (hd : q ∣ p) (V : ZMod q → ℂ) (j : ℕ) :
    gowersMoment j (liftPeriod hd V) = gowersMoment j V := by
  induction j generalizing V with
  | zero =>
    change (𝔼 x, V (reduce hd x)) = 𝔼 x, V x
    exact period_expect hd _
  | succ j ih =>
    have he (h : ZMod p) : multiplicativeDerivative (liftPeriod hd V) h =
        liftPeriod hd (multiplicativeDerivative V (reduce hd h)) := by
      funext x
      simp only [multiplicativeDerivative,liftPeriod,reduce,map_add]
      rfl
    rw [gowersMoment,gowersMoment]
    simp_rw [he,ih]
    exact period_expect hd (fun t => gowersMoment j (multiplicativeDerivative V t))

theorem period_cube (hd : q ∣ p) (V : ZMod q → ℂ) :
    gowersNorm 3 (liftPeriod hd V)^8 = gowersNorm 3 V^8 := by
  simp only [gowersNorm,period_moment]

omit [NeZero p] in
theorem thin_unit (hv : UnitBound V₀) (hB : (q:ℝ) ≤ B) : Thin B V₀ := by
  constructor
  · have hh (ξ : ZMod q) : ‖ft V₀ ξ‖ ≤ 1 := by
      refine (RCLike.norm_expect_le (K := ℂ)).trans
        ((expect_le_expect (g := fun _ => (1:ℝ)) fun x _ => ?_).trans_eq (Fintype.expect_const _))
      rw [norm_mul,norm_star,wave_norm,mul_one]
      exact hv _
    exact (sum_le_sum (fun ξ _ => hh ξ)).trans (by simpa using hB)
  intro ξ _
  have he : addOrderOf ξ ∣ q := addOrderOf_dvd_of_nsmul_eq_zero (by simp [nsmul_eq_mul])
  exact le_trans (by exact_mod_cast Nat.le_of_dvd (NeZero.pos _) he) hB

end
end
end Collisions.Separate
