module

public import MixedCube.BandSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A finite scale range for the nonzero mode estimate -/

namespace Collisions.Axes
open Finset Real Filter Complements Plane Rectangles Sampling.Cubes Sampling.Poles
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b : ℤ} {x y z : Point}

variable {E T C A Q O α β γ : ℝ} {w : Point} {D₀ k₀ : ℤ} {b₁ b₂ : Frame p}
  {l : Fin 4 → Point} {G : Data d 4} {Ψ : Point → ℂ} {s : Finset (Frame p)}
    {t : Finset Point}

variable {ρ : Residue d} {u₁ u₂ : Residue p} {A₁ A₂ : Fin 4 → Point}
    {f₁ f₂ : Fin 4 → ℤ → ℂ} {c : ZMod p} {ω : Residue d → ℂ}

structure PrimeBand (L : ℝ) (p : ℕ) : Prop where
  large : 1024 ≤ L
  low : L^120 ≤ (p:ℝ)
  high : (p:ℝ) ≤ L^2305

structure Scaled (G : Data d 4) (L T R H U : ℝ) : Prop where
  radius : L^4798 ≤ T
  outer : T ≤ R
  step : (d:ℝ) ≤ L^98
  major : 0 ≤ U
  rows : U ≤ L^4
  weight : H ≤ L^55
  phase : |((G.k*G.D:ℤ):ℝ)| ≤ d*L^34*T^2

namespace PrimeBand
variable (h : PrimeBand L p)
include h

theorem one : 1 ≤ L := by linarith [h.large]

theorem pos : 0 < L := zero_lt_one.trans_le h.one

theorem prime_pos : 0 < (p:ℝ) := lt_of_lt_of_le (pow_pos h.pos _) h.low

theorem above : L^10 ≤ (p:ℝ) := (pow_le_pow_right₀ h.one (by decide : 10 ≤ 120)).trans h.low

theorem root : L^60 ≤ √(p:ℝ) := by
  apply Real.le_sqrt_of_sq_le
  rw [← pow_mul]
  exact h.low

theorem slow (h₁ : 0 ≤ ε) {k : ℕ} (h₂ : 2305*ε ≤ (k:ℝ)) :
    1/L^k ≤ (p:ℝ)^(-ε) := by
  have hp := h.pos
  have hq := h.prime_pos
  rw [Real.rpow_neg hq.le,one_div]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  refine (Real.rpow_le_rpow hq.le h.high h₁).trans ?_
  rw [← Real.rpow_natCast_mul hp.le]
  exact (Real.rpow_le_rpow_of_exponent_le h.one (by simpa using h₂ :
    (↑(2305:ℕ):ℝ)*ε ≤ k)).trans_eq (Real.rpow_natCast _ _)

theorem gain_lower : 1/L^10 ≤ gain p :=
  h.slow (by norm_num) (by norm_num)

theorem saving_lower : 1/L^19 ≤ saving p :=
  h.slow (by norm_num) (by norm_num)

theorem diagonal {J : ℝ} (hj : 0 ≤ J) (hh : J ≤ L^5) :
    J^10/((p:ℝ)*gain p) ≤ 1/√(p:ℝ) := by
  have hl := h.pos
  have hp := h.prime_pos
  have hg := lt_of_lt_of_le (by positivity) h.gain_lower
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have h₀ : J^10*L^10 ≤ √(p:ℝ) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hj hh 10)
      (by positivity : 0 ≤ L^10)).trans ((by ring : (L^5)^10*L^10=L^60).le.trans h.root)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.gain_lower hp.le)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_one,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right h₀ (by positivity)).trans_eq (Real.mul_self_sqrt hp.le)

end PrimeBand

end
end
end Collisions.Axes
