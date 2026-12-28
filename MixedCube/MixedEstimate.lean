module

public import MixedCube.CubeMargins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Proposition 4.2 for fourth-moment input -/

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


/-- Proposition 4.2. The group may be cyclic of any comparable order.
The threshold in the conclusion includes an arbitrary subpower loss. -/
theorem proposition_4_2 (hs : 0 < σ) (hσ : σ < sigmaStar γ) (hu : 5*σ < 4*u)
    (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (M N : ℝ) (p : ℕ) [NeZero p] (a b : ℤ → ℂ) (F : ZMod p → ℂ),
      X = M*N → X^γ ≤ M → M ≤ N → 4000*X ≤ p → (p:ℝ) ≤ 8000*X →
      (∀ i ∈ dyad M, ‖a i‖ ≤ 1) → (∀ j ∈ dyad N, ‖b j‖ ≤ 1) →
      Fourth F 1 → gowersNorm 2 F ≤ X^(-u) →
      ‖insertAt 3 (convolution p M N a b) F‖ ≤ X^(ε-σ/2)*gowersNorm 3 F^4 := by
  obtain ⟨w,hw,hwe,hl,hr,hf⟩ := margins_exist hσ hu he
  filter_upwards [eventual_setup hw,eventually_rpow_dominates 2 hwe,
    eventually_ge_atTop (1:ℝ)] with X h hb hx M N p _ a b F heq hm hn hp hq ha hc hF hg
  have hh : 0 < γ := by linarith [(lt_min_iff.mp hσ).1]
  have h0 := h M N p heq ((Real.one_le_rpow hx hh.le).trans hm) hn hp hq
  obtain ⟨hm',hx',hv⟩ := cube_margins hx hl hr hf hg
  refine (finite_cube h0 (Real.one_le_rpow hx (by positivity : 0 ≤ σ/2)) (hm'.trans hm)
    (hx'.trans_eq heq) hv hF ha hc).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [Real.rpow_sub (zero_lt_one.trans_le hx)]
  exact div_le_div_of_nonneg_right (by linarith [h0.b.one]) (by positivity)

end
end
end Collisions.Cube
