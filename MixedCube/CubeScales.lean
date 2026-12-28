module

public import MixedCube.TotalCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Reusable scale conditions for the two convolution estimates -/

namespace Collisions.Cube
open Finset Complements Rows Amplification Sampling.Cubes Spectrum Products Insertion
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate

variable {M N X T V Y Z R A B σ u γ ε η : ℝ} {a b : ℤ → ℂ}


variable {p : ℕ} [NeZero p]  {F G : ZMod p → ℂ}
  {H : Finset (ZMod p)} {ξ : ZMod p → ZMod p}


structure Setup (M N T : ℝ) (p : ℕ) : Prop where
  m : 1 ≤ M
  mn : M ≤ N
  big : 10^24 ≤ T
  lo : 4000*(M*N) ≤ p
  hi : (p:ℝ) ≤ 8000*(M*N)
  b : Budget (M*N) T
  l : Pairs.LayerBound (M*N) T
  log : 1 + Real.log p ≤ T
  powers : (p:ℝ) ≤ (M*N)^20

namespace Setup
variable (h : Setup M N T p)
include h
omit [NeZero p]
theorem mp : 0 < M := zero_lt_one.trans_le h.m
theorem n : 1 ≤ N := h.m.trans h.mn
theorem np : 0 < N := zero_lt_one.trans_le h.n
theorem mx : M ≤ M*N := le_mul_of_one_le_right h.mp.le h.n
theorem pp : 0 < p := by exact_mod_cast (show (0:ℝ) < p by linarith [h.lo,h.b.scale])
theorem small : 16*M*N < p := by linarith [h.b.scale,h.lo]
theorem scale (hr : 1 ≤ R) (hm : T^2048*R^4 ≤ M)
    (hx : T^4096*R^20 ≤ M*N) : Graph.Scale M N R T := by
  refine ⟨h.big,hr,h.mn,hm,?_,hx,h.b,?_⟩
  · apply le_of_sq_le_sq _ h.np.le
    rw [mul_pow,← pow_mul,← pow_mul]
    exact hx.trans (by rw [sq];exact mul_le_mul_of_nonneg_right h.mn h.np.le)
  · have := h.mp
    exact le_trans (add_le_add le_rfl (Real.log_le_log (by positivity)
      (by linarith [h.lo,h.mx] : 8*M ≤ p))) h.log

theorem limits (hs : Graph.Scale M N R T) : Labels.Limits M N R T p := by
  refine ⟨h.m,h.n,?_,Labels.limits_upper hs,Labels.limits_small hs,?_,h.big,h.pp,?_,?_,
    h.log,h.powers,h.b,h.l⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs.one) (one_le_pow₀ hs.density)
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs.one) (one_le_pow₀ hs.density)
  · exact h.hi.trans (mul_le_mul_of_nonneg_right (by linarith [h.big])
      (zero_le_one.trans h.b.scale))
  · exact (show M*N ≤ (p:ℝ) by linarith [h.b.scale,h.lo]).trans
      (le_mul_of_one_le_left (by positivity) h.b.one)

end Setup

end
end
end Collisions.Cube
