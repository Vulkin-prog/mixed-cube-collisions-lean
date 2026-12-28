module

public import MixedCube.GaussSpectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # The common-period profile as a sum of dilated primitive characters -/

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


abbrev Slots (s : Band) := ↥(s.1.divisors)

theorem multiple_level (h : levelOf s ∣ q) (i : Slots s) : (i:ℕ)*s.2.modulus ∣ q :=
  (mul_dvd_mul_right (Nat.mem_divisors.mp i.property).1 s.2.modulus).trans h

theorem slot_pos (i : Slots s) : 0 < (i:ℕ) := Nat.pos_of_mem_divisors i.property

def scaledPiece (h : levelOf s ∣ q) (i : Slots s) (x : ZMod q) :=
  gauss s * amplitude s.1 i s.2.character *
    liftPeriod (multiple_level h i) (progression i s.2.character) x

theorem piece_eq (h : levelOf s ∣ q) (i : Slots s) (n : ℕ) :
    scaledPiece h i n = gauss s * (if (i:ℕ) ∣ n then amplitude s.1 i s.2.character *
      s.2.character ((n/i.val:ℕ):ZMod s.2.modulus) else 0) := by
  let _ := s.2.positive
  let _ : NeZero i.val := ⟨(slot_pos i).ne'⟩
  rw [scaledPiece,lift_nat,progression_nat]
  split <;> ring

def periodicProfile [NeZero (levelOf s)] (h : levelOf s ∣ q) := liftPeriod h (gaussWave (lifted s))

theorem periodic_nat [NeZero (levelOf s)] (h : levelOf s ∣ q) (n : ℕ) :
    periodicProfile h (n:ZMod q) = profile s n := by
  rw [periodicProfile,lift_nat,profile_wave]

theorem periodic_decomposition [NeZero q] [NeZero (levelOf s)]
    (h : levelOf s ∣ q) (hr : 0 < s.1) :
    periodicProfile h = fun x => ∑ i : Slots s, scaledPiece h i x := by
  funext x
  conv_lhs => rw [← ZMod.natCast_zmod_val x,periodic_nat,profile_eq hr]
  conv_rhs => arg 2;ext i;rw [← ZMod.natCast_zmod_val x,piece_eq]
  rw [← mul_sum,score,divisorTrace]
  exact congrArg (gauss s * ·) (sum_coe_sort _ _).symm

theorem slot_factor (hr : 0 < s.1) (i : Slots s) :
    ‖gauss s * amplitude s.1 i s.2.character‖^8 * (1/(i.val:ℝ))^4 ≤ 1 := by
  have hh := slot_pos i
  have hi : (i.val:ℝ) ≤ s.1 := by exact_mod_cast Nat.le_of_dvd hr (Nat.mem_divisors.mp i.property).1
  have he : ‖gauss s * amplitude s.1 i s.2.character‖ ≤ √(i.val:ℝ) := by
    rw [norm_mul,gauss_norm hr]
    refine (mul_le_mul_of_nonneg_left (amplitude_norm ..) (by positivity)).trans ?_
    rw [one_div,inv_mul_le_iff₀ (by positivity)]
    exact le_trans (Real.mul_self_sqrt (Nat.cast_nonneg i.val)).symm.le
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hi) (by positivity))
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) he _)
    (by positivity : 0 ≤ (1/(i.val:ℝ))^4)).trans_eq ?_
  rw [show 8 = 2*4 from rfl,pow_mul,Real.sq_sqrt (by positivity)]
  field_simp

end
end
end Collisions.Separate
