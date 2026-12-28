module

public import MixedCube.RawMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # The normalized primitive character at an imprimitive level -/

namespace Collisions.Mass
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter MeasureTheory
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


/-- A band indexes the inverse of the primitive character in the paper. -/
def levelOf (s : Band) := s.1 * s.2.modulus

theorem level_pos (hr : 0 < s.1) : 0 < levelOf s :=
  Nat.mul_pos hr (Nat.pos_of_ne_zero s.2.positive.out)

def lifted (s : Band) : DC (levelOf s) :=
  (DirichletCharacter.changeLevel (show s.2.modulus ∣ levelOf s from dvd_mul_left _ _) s.2.character)⁻¹

def profile (s : Band) (n : ℕ) :=
  shiftedGauss (lifted s) (levelOf s) n / (√(levelOf s:ℝ):ℂ)

def gauss (s : Band) : ℂ :=
  let _ := s.2.positive
  gaussSum s.2.character⁻¹ ZMod.stdAddChar / (√(levelOf s:ℝ):ℂ)

theorem profile_eq (hr : 0 < s.1) (n : ℕ) : profile s n = gauss s * score s n := by
  let _ := s.2.positive
  have hd : 0 < s.2.modulus := NeZero.pos _
  unfold profile lifted gauss score
  rw [induced_gauss (level_pos hr) _ s.2.primitive,
    show levelOf s / s.2.modulus = s.1 from Nat.mul_div_cancel _ hd]
  ring

theorem gauss_norm (hr : 0 < s.1) : ‖gauss s‖ = 1/√(s.1:ℝ) := by
  let _ := s.2.positive
  have hd : 0 < s.2.modulus := NeZero.pos _
  unfold gauss
  rw [norm_div,DirichletCharacter.norm_gaussSum_stdAddChar s.2.primitive.inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),levelOf,
    Nat.cast_mul,Real.sqrt_mul (by positivity)]
  field_simp

def ratioPhi (s : Band) : ℂ := (levelOf s:ℂ) / (levelOf s).totient

theorem density_eq (hr : 0 < s.1) :
    density s = ratioPhi s * conj (gauss s) * gauss s := by
  rw [mul_assoc,Complex.conj_mul',gauss_norm hr,← Complex.ofReal_pow,div_pow,
    Real.sq_sqrt (by positivity),one_pow]
  unfold ratioPhi levelOf density
  push_cast
  field_simp

theorem ratio_le (hr : 0 < s.1) (hd : ((levelOf s).divisors.card:ℝ) ≤ D) :
    ‖ratioPhi s‖ ≤ D := by
  rw [ratioPhi,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  exact (FreeNumerator.phi_ratio (level_pos hr)).trans hd

end
end
end Collisions.Mass
