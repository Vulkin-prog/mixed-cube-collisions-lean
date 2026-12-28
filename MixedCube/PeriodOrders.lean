module

public import MixedCube.SeparatedFourth
public import KloostermanComplements.PeriodAtom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Passing exact orders and Fourier mass to a common period -/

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

theorem frequency_order (h : q ∣ p) (ν : ZMod q) :
    addOrderOf (frequency h ν) = addOrderOf ν := by
  have ht := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) h) (NeZero.pos q)
  have he : p.gcd (ν.val * (p/q)) = q.gcd ν.val * (p/q) := by
    rw [← Nat.gcd_mul_right,Nat.mul_div_cancel' h]
  rw [frequency,ZMod.addOrderOf_coe _ (NeZero.ne p),he]
  conv_rhs => rw [← ZMod.natCast_zmod_val ν,ZMod.addOrderOf_coe _ (NeZero.ne q)]
  exact (congrArg (fun z : ℕ => z/(q.gcd ν.val * (p/q))) (Nat.mul_div_cancel' h).symm).trans
    (Nat.mul_div_mul_right _ _ ht)

theorem frequency_level (h : q ∣ p) (ν : ZMod q) (l : ℕ) :
    addOrderOf (l • frequency h ν) = addOrderOf (l • ν) := by
  rw [addOrderOf_nsmul,addOrderOf_nsmul,frequency_order]

theorem lift_cost (h : q ∣ p) (V : ZMod q → ℂ) : cost (liftPeriod h V) = cost V := by
  symm
  refine Fintype.sum_of_injective (frequency h) (frequency_inj h) _ _
    (fun ξ hξ => ?_) (fun ν => ?_)
  · exact norm_eq_zero.mpr (not_ne_iff.mp fun he => hξ (lift_support h he))
  rw [lift_coeff]

theorem lift_pure (h : q ∣ p) (hv : Pure B l k V₀) : Pure B l k (liftPeriod h V₀) := by
  constructor
  · constructor
    · exact (lift_cost h _).trans_le hv.mass
    intro ξ he
    obtain ⟨ν,rfl⟩ := lift_support h he
    rw [frequency_order]
    rw [lift_coeff] at he
    exact hv.order _ he
  intro ξ he
  obtain ⟨ν,rfl⟩ := lift_support h he
  rw [frequency_level]
  rw [lift_coeff] at he
  exact hv.level _ he

omit [NeZero p] [NeZero q] in
theorem lift_nat (h : q ∣ p) (V : ZMod q → ℂ) (i : ℕ) :
    liftPeriod h V (i:ZMod p) = V i := by rw [liftPeriod,map_natCast]

end
end
end Collisions.Separate
