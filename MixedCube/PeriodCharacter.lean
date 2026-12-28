module

public import MixedCube.PeriodMeans
public import KloostermanComplements.PrimitiveCube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Primitive frequencies on a masked progression -/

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

variable [NeZero l] [NeZero d]


def progression (l : ℕ) (χ : DirichletCharacter ℂ d) := periodic l (fun x => χ x)

theorem progression_nat (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ d) (n : ℕ) :
    progression l χ (n:ZMod (l*d)) = if l ∣ n then χ ((n/l:ℕ):ZMod d) else 0 := by
  by_cases h : l ∣ n
  · obtain ⟨i,rfl⟩ := h
    have hh : ((l*i:ℕ):ZMod (l*d)) = stretchIndex l (i:ZMod d) := by
      have ht := inclusion_cast (l := l) (m := d) (i:ℤ)
      simp only [Int.cast_mul,Int.cast_natCast] at ht
      rw [← Nat.cast_mul] at ht
      rw [← ht,← ZMod.natCast_zmod_val (inclusion l d (i:ZMod d)),inclusion_val]
      rfl
    rw [ite_eq_left (dvd_mul_right _ _),Nat.mul_div_cancel_left _ (NeZero.pos _),
      hh,progression,periodic_at]
  rw [ite_eq_right h,progression,periodic,ZMod.val_natCast,
    ite_eq_right (not_congr (Nat.dvd_mod_iff (dvd_mul_right l d)) |>.mpr h)]

omit [NeZero l] [NeZero d] in
theorem progression_unit (χ : DirichletCharacter ℂ d) :
    UnitBound (progression l χ) := by
  intro z
  unfold progression periodic
  split
  · exact χ.norm_le_one _
  simp

omit [NeZero l] in
theorem primitive_order (hχ : χ.IsPrimitive) {y : ZMod d}
    (hy : ft (fun x => χ x) y ≠ 0) : addOrderOf y = d := by
  have hu : IsUnit (-y) := by
    by_contra ht
    apply hy
    rw [ft_dirichlet hχ,(χ⁻¹).map_nonunit ht,zero_mul,zero_div]
  have hc : Nat.Coprime y.val d := (ZMod.isUnit_iff_coprime _ _).mp
    (by rw [ZMod.natCast_zmod_val];simpa using hu)
  conv_lhs => rw [← ZMod.natCast_zmod_val y,ZMod.addOrderOf_coe _ (NeZero.ne d)]
  rw [hc.symm.gcd_eq_one,Nat.div_one]

theorem progression_pure (hχ : χ.IsPrimitive) (hB : ((l*d:ℕ):ℝ) ≤ B) :
    Pure B l d (progression l χ) := by
  refine ⟨thin_unit (progression_unit _) hB,fun ξ hξ => ?_⟩
  rw [progression,periodic_ft] at hξ
  have hn := primitive_order hχ (left_ne_zero_of_mul (show
    ft (fun x => χ x) (ξ.val:ZMod d) * (l:ℂ)⁻¹ ≠ 0 by rwa [← div_eq_mul_inv]))
  rw [ZMod.addOrderOf_coe _ (NeZero.ne d)] at hn
  conv_lhs => rw [← ZMod.natCast_zmod_val ξ,nsmul_eq_mul,← Nat.cast_mul,
    ZMod.addOrderOf_coe _ (NeZero.ne _),Nat.gcd_mul_left,Nat.mul_div_mul_left _ _ (NeZero.pos l)]
  exact hn

end
end
end Collisions.Separate
