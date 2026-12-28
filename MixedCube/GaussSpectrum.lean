module

public import MixedCube.ProgressionCube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Exact Fourier coefficients of a profile at an arbitrary inducing level -/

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


variable [NeZero q]

def gaussWave (ψ : DirichletCharacter ℂ q) (x : ZMod q) :=
  ∑ ν, (ψ ν/(√(q:ℝ):ℂ))*wave ν x

theorem gaussWave_nat (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    gaussWave ψ (n:ZMod q) = shiftedGauss ψ q n / (√(q:ℝ):ℂ) := by
  rw [shiftedGauss,← FreeNumerator.sum_val,sum_div,gaussWave]
  refine sum_congr rfl fun ξ _ => ?_
  rw [Nat.cast_mul,ZMod.natCast_zmod_val,FreeNumerator.ch_std,wave]
  ring

theorem gaussWave_ft (ψ : DirichletCharacter ℂ q) (ν : ZMod q) :
    ft (gaussWave ψ) ν = ψ ν/(√(q:ℝ):ℂ) := by
  unfold gaussWave
  rw [ft_sum univ (fun ξ x => ψ ξ/(√(q:ℝ):ℂ)*wave ξ x)]
  simp [ft_mul,ft_wave]

theorem gaussWave_cost (ψ : DirichletCharacter ℂ q) : cost (gaussWave ψ) ≤ √(q:ℝ) := by
  have hp := NeZero.pos q
  unfold cost
  refine (sum_le_sum (g := fun _ => 1/√(q:ℝ)) fun ν _ => ?_).trans_eq ?_
  · rw [gaussWave_ft,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (ψ.norm_le_one _) (by positivity)
  rw [sum_const,nsmul_eq_mul,card_univ,ZMod.card,mul_one_div,div_eq_iff (by positivity),
    Real.mul_self_sqrt (by positivity)]

theorem gaussWave_order (ψ : DirichletCharacter ℂ q) (h : ft (gaussWave ψ) ξ ≠ 0) : addOrderOf ξ = q := by
  have hu : IsUnit ξ := by
    by_contra ht
    apply h
    rw [gaussWave_ft,ψ.map_nonunit ht,zero_div]
  have hc : Nat.Coprime ξ.val q := (ZMod.isUnit_iff_coprime _ _).mp
    (by rw [ZMod.natCast_zmod_val];exact hu)
  conv_lhs => rw [← ZMod.natCast_zmod_val ξ,ZMod.addOrderOf_coe _ (NeZero.ne q)]
  rw [hc.symm.gcd_eq_one,Nat.div_one]

theorem gaussWave_pure (ψ : DirichletCharacter ℂ q) (hB : (q:ℝ) ≤ B) :
    Pure B 1 q (gaussWave ψ) := by
  have hh : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have ht : √(q:ℝ) ≤ q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    nlinarith
  refine ⟨⟨(gaussWave_cost ψ).trans (ht.trans hB),fun ξ he => ?_⟩,fun ξ he => ?_⟩
  · rw [gaussWave_order ψ he]
    exact hB
  rw [one_smul,gaussWave_order ψ he]

omit [NeZero q] in
theorem profile_wave [NeZero (levelOf s)] (n : ℕ) :
    profile s n = gaussWave (lifted s) (n:ZMod (levelOf s)) := (gaussWave_nat ..).symm

end
end
end Collisions.Separate
