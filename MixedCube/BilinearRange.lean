module

public import MixedCube.SharpSaving
public import MixedCube.JointDensity
public import MixedCube.FixedRows
public import MixedCube.SecondCount
public import KloostermanComplements.AmplifiedSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A single real scale for the three Cauchy inequalities -/

namespace Collisions.Bilinear
open Finset Real Filter Complements Plane Columns Sampling.Cubes Amplification Column
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ μ : Type*} {s₀ t₀ : Finset ι} {f : ι → κ} {g₀ : ι → μ}
  {a b c d p q r s t u v g k l m n z e j h : ℤ} {X Z A B C D : Point}
  {Y H R J G L N E K T W ε δ Δ σ S ρ : ℝ} {p₀ m₀ i₀ j₀ : ℕ}


/-- The subpower factor x is chosen only at the end. P and A encode L^ρ
and L^((1−2ρ)/24). The lower bound on T is deliberately weakened. -/
structure Stage where
  Y : ℝ
  L : ℝ
  x : ℝ
  P : ℝ
  A : ℝ
  S : ℝ
  T : ℝ
  N : ℝ
  a : ℤ
  large : 10^18 ≤ x
  reserve : Determinant.Reserve L Y (x^10)
  budget : Budget Y x
  log : 1000000*(1+Real.log Y) ≤ x
  spare : x^100000 ≤ A
  scale : P^2*A^24 = L
  base : 1 ≤ P
  sLo : 1 ≤ x*S
  sHi : S ≤ x*P
  tPos : 0 < T
  tLo : 1 ≤ T^2*A
  tHi : T ≤ x*P
  nLo : Y ≤ x*N*S
  nHi : N*S ≤ x*Y
  ne : a ≠ 0
  target : |(a:ℝ)| ≤ x*(Y*S)*N
  hyperbola : Second.Ready L

namespace Stage
variable (w : Stage)

def M := w.Y*w.S
def Q := w.Y*w.T
def U := max 1 (w.S/w.T)
def V := max 1 (w.T/w.S)
def W₀ := w.Y^2*w.L^2*w.S^2
def V₀ (G : ℝ) := Second.V₀ w.Y w.L w.S w.T G
def A₀ (G : ℝ) := w.Y^2*w.L^5*w.S^6*G^2/w.T^4

theorem xp : 0 < w.x := by linarith [w.large]
theorem xone : 1 ≤ w.x := by linarith [w.large]
theorem yp : 0 < w.Y := zero_lt_one.trans_le w.budget.scale
theorem yone : 1 ≤ w.Y := w.budget.scale
theorem lp : 0 < w.L := w.reserve.pos
theorem lone : 1 ≤ w.L := w.reserve.one
theorem pp : 0 < w.P := zero_lt_one.trans_le w.base
theorem aone : 1 ≤ w.A := (one_le_pow₀ w.xone).trans w.spare
theorem ap : 0 < w.A := zero_lt_one.trans_le w.aone
theorem sp : 0 < w.S := pos_of_mul_pos_right (zero_lt_one.trans_le w.sLo) w.xp.le
theorem tp : 0 < w.T := w.tPos
theorem mp : 0 < w.M := mul_pos w.yp w.sp
theorem qp : 0 < w.Q := mul_pos w.yp w.tp
theorem np : 0 < w.N :=
  pos_of_mul_pos_right (pos_of_mul_pos_left (w.yp.trans_le w.nLo) w.sp.le) w.xp.le
theorem uone : 1 ≤ w.U := le_max_left ..
theorem vone : 1 ≤ w.V := le_max_left ..
theorem up : 0 < w.U := zero_lt_one.trans_le w.uone
theorem vp : 0 < w.V := zero_lt_one.trans_le w.vone

theorem mono {m n : ℕ} (hm : m ≤ n) : w.x^m ≤ w.x^n := pow_le_pow_right₀ w.xone hm
theorem lmono {m n : ℕ} (hm : m ≤ n) : w.L^m ≤ w.L^n := pow_le_pow_right₀ w.lone hm
theorem ymono {m n : ℕ} (hm : m ≤ n) : w.Y^m ≤ w.Y^n := pow_le_pow_right₀ w.yone hm
theorem small {m : ℕ} (hm : m ≤ 100000) : w.x^m ≤ w.A := (w.mono hm).trans w.spare
theorem xa : w.x ≤ w.A := (le_self_pow₀ w.xone (by decide)).trans w.spare
theorem xl : w.x ≤ w.L := w.xa.trans (by
  rw [← w.scale]
  exact (le_self_pow₀ w.aone (by decide)).trans
    (le_mul_of_one_le_left (by have := w.ap;positivity) (one_le_pow₀ w.base)))
theorem ly : w.L ≤ w.Y := by rw [w.reserve.scale];exact le_self_pow₀ w.lone (by decide)

end Stage

end
end
end Collisions.Bilinear
