module

public import MixedCube.CubeScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The finite mixed estimate with a free threshold -/

namespace Collisions.Cube
open Finset Complements Rows Amplification Sampling.Cubes Spectrum Products Insertion Filter
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate

variable {M N X T V Y Z R A B σ u γ ε η : ℝ} {a b : ℤ → ℂ}
  {m n i j k v r s : ℤ} {S : Finset ℤ}

variable {p : ℕ} [NeZero p] {h y l t x : ZMod p} {F G : ZMod p → ℂ}
  {H : Finset (ZMod p)} {ξ : ZMod p → ZMod p}


theorem eventual_setup (hu : 0 < u) :
    ∀ᶠ X : ℝ in atTop, ∀ (M N : ℝ) (p : ℕ), X = M*N → 1 ≤ M → M ≤ N →
      4000*X ≤ p → (p:ℝ) ≤ 8000*X → Setup M N (X^u) p := by
  filter_upwards [budget_eventually hu,Pairs.layers_eventually hu,
    (tendsto_rpow_atTop hu).eventually (eventually_ge_atTop (10^24:ℝ)),
    Graph.log_cost hu (1+Real.log 8000),eventually_ge_atTop (8000:ℝ)] with
    x hb hl ht ho hx M N p he hm hn hp hq
  have hpx := zero_lt_one.trans_le hb.scale
  have hpp : (0:ℝ) < p := by linarith
  refine ⟨hm,hn,ht,by rwa [← he],by rwa [← he],he ▸ hb,he ▸ hl,?_,?_⟩
  · have hh := Real.log_le_log hpp hq
    rw [Real.log_mul (by norm_num) hpx.ne'] at hh
    linarith
  · rw [← he]
    exact hq.trans ((mul_le_mul_of_nonneg_right hx hpx.le).trans (by
      rw [← sq];exact pow_le_pow_right₀ hb.scale (by decide)))

theorem finite_cube (hs : Setup M N T p) (hy : 1 ≤ Y)
    (hM : T^2052*Y^16 ≤ M) (hX : T^4116*Y^80 ≤ M*N)
    (hf : T^17*Y^10*gowersNorm 2 F^4 ≤ 1) (hF : Fourth F 1)
    (ha : ∀ i ∈ dyad M, ‖a i‖ ≤ 1) (hb : ∀ j ∈ dyad N, ‖b j‖ ≤ 1) :
    ‖insertAt 3 (convolution p M N a b) F‖ ≤ (T+1)/Y*gowersNorm 3 F^4 := by
  have h := hs.scale (one_le_mul_of_one_le_of_one_le hs.b.one (one_le_pow₀ (n := 4) hy))
    (le_trans (le_of_eq (by ring)) hM) (le_trans (le_of_eq (by ring)) hX)
  have hc := convolution_fourth hs.mp hs.np (by linarith [hs.lo,hs.b.scale] : 4*(M*N) < p)
    hs.b hs.powers ha hb
  obtain ⟨H,ξ,hch⟩ := choose_mode (convolution p M N a b) F Y
  have hy' := zero_lt_one.trans_le hy
  exact hch.insertion hy' hF hs.b.pos.le hc
    (sparse_selection h (hs.limits h) hs.small hy' hf hF ha hb hch)

end
end
end Collisions.Cube
