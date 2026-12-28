module

public import MixedCube.SubgroupMoment
public import MixedCube.CharacterCube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # The exact cubic norm on a progression, including shared prime factors -/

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


theorem inclusion_stretch (z : ZMod d) : inclusion l d z = stretchIndex l z :=
  ZMod.val_injective _ ((inclusion_val z).trans (stretchIndex_val z).symm)

theorem progression_moment (χ : DirichletCharacter ℂ d) :
    gowersMoment 3 (progression l χ) =
      (1/(l:ℂ))^4 * gowersMoment 3 (fun x => χ x) := by
  have hh (x : ZMod (l*d)) (hx : x ∉ Set.range (inclusion l d)) : progression l χ x = 0 := by
    by_contra ht
    obtain ⟨i,_,hi⟩ := mem_image.mp (periodic_support ht)
    exact hx ⟨i,(inclusion_stretch i).trans hi⟩
  have ha (x : ZMod d) : progression l χ (inclusion l d x) = χ x := by
    rw [inclusion_stretch,progression,periodic_at]
  have he := subgroup_moment (inclusion_injective l d) hh ha 3
  have hl := NeZero.pos l
  have hd := NeZero.pos d
  rw [ZMod.card,ZMod.card,Nat.cast_mul,show (d:ℂ)/(l*d) = 1/l by field_simp] at he
  exact he

theorem progression_cube (χ : DirichletCharacter ℂ d) :
    gowersNorm 3 (progression l χ)^8 =
      (1/(l:ℝ))^4 * gowersNorm 3 (fun x => χ x)^8 := by
  have he := congrArg norm (progression_moment (l := l) χ)
  rw [norm_mul,norm_pow,norm_div,norm_one,Complex.norm_natCast,norm_gowersMoment,
    norm_gowersMoment,← gowersNorm_pow,← gowersNorm_pow] at he
  exact he

theorem sharp_mask (hχ : χ.IsPrimitive) (hd : (d.divisors.card:ℝ) ≤ D) :
    gowersNorm 3 (progression l χ)^8 ≤ (1/(l:ℝ))^4 * (4*D^3/d) := by
  rw [progression_cube]
  refine mul_le_mul_of_nonneg_left ((Local.primitive_eighth hχ).trans ?_) (by positivity)
  gcongr

end
end
end Collisions.Separate
