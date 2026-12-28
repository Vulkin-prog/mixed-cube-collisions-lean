module

public import MixedCube.OpeningStatement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Opening edges with an arbitrary subpower loss -/

namespace Collisions.Graph
open Finset Complements Complements.Rows Filter
open scoped Classical

@[expose] public section
noncomputable section

variable {ε δ X ρ : ℝ}

theorem rpow_cost {u : ℝ} {k : ℕ} (hx : 1 ≤ X) (hu : u*k ≤ δ) :
    (X^u)^k ≤ X^δ := by
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hx)]
  exact Real.rpow_le_rpow_of_exponent_le hx hu

/-- Lemma 2.3. We allow signed vertex positions and error 4/N. The output
also gives the real displacement from the end of Section 2. No discretization
of the labels is needed at this point. -/
theorem lemma_2_3 (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (M N ρ b : ℝ) (f g : ℤ → ℝ) (E : Finset Edge),
      X = M*N → 1 ≤ M → M ≤ N → 0 < ρ → ρ ≤ 1 → Dense X M ε ρ →
      Geometry M E → ρ*M^2 ≤ E.card → TestEdges N b f g E →
      ∃ (A B : ℝ) (F : Finset Edge) (u x : Edge → ℚ),
        A ≤ X^δ*(1/ρ)^5 ∧ B ≤ X^δ*(1/ρ)^6 ∧
        Selection M N (1/ρ) A B (X^δ*(1/ρ)^4) b f g E F u x := by
  let v := min (ε/1024) (δ/10)
  have hp : 0 < v := by unfold v;positivity
  have ha : 1024*v ≤ ε := by unfold v;linarith [min_le_left (ε/1024) (δ/10)]
  have hb : v*10 ≤ δ := by unfold v;linarith [min_le_right (ε/1024) (δ/10)]
  filter_upwards [eventual_scale hp ha] with X h M N r b f g E hx hm ho hr hl hd' geo hc ht
  have hs := h M N r hx hm ho hr hl hd'
  have hu : 1 ≤ X := hx.symm ▸ hs.budget.scale
  have hv : (X^v)^6 ≤ X^δ := rpow_cost hu (by norm_num;linarith)
  obtain ⟨Q,hQ⟩ := open_data hs geo ht (by rwa [one_div,div_inv_eq_mul,mul_comm])
  have hh := hQ.select
  refine ⟨_,_,_,_,_,mul_le_mul_of_nonneg_right hv (by positivity),
    mul_le_mul_of_nonneg_right (rpow_cost hu (by norm_num;exact hb)) (by positivity),
    hh.subset,hh.many,hh.positive,hh.order,hh.consecutive,hh.mark,hh.close,?_⟩
  intro hn
  obtain ⟨u,hu',he'⟩ := hh.common hn
  exact ⟨u,hu'.trans (mul_le_mul_of_nonneg_right hv (by positivity)),he'⟩

end
end
end Collisions.Graph
