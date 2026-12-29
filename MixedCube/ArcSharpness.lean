module

public import MixedCube.ArcLifts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Optimal exponent and a failure at the signed endpoint -/

namespace Collisions.Packing
open Finset Real Filter Complements.Rows Graph Pairs
open scoped Classical

@[expose] public section
noncomputable section

variable {ε γ δ : ℝ}

/-- No larger exponent works in the original positive box. Even the
right-hand cover alone fails, with any fixed constants, at density
parameter 1/16 and zero edge error. -/
theorem exponent_sharp {C : ℝ} (hd : 0 ≤ δ) (hu : δ < 1/10) (he : ε < 1/20)
    (hg : δ < 2*γ) (hc : 0 < C) :
    ∀ᶠ X : ℝ in atTop, ∃ (M N : ℝ) (f g : ℤ → ℝ) (E : Finset Edge),
      X = M*N ∧ 1 ≤ M ∧ M ≤ N ∧ Dense X M ε (1/16) ∧ (1/16)*M^2 ≤ E.card ∧
      (∀ e ∈ E, 1 ≤ e.1 ∧ (e.1:ℝ) ≤ M ∧ 1 ≤ e.2 ∧ (e.2:ℝ) ≤ 4*M ∧
        M < (e.2:ℝ)-e.1 ∧ (e.2:ℝ)-e.1 ≤ 2*M ∧ Same (((e.2:ℝ)-e.1)*(g e.2-f e.1)) 0) ∧
      (∃ p : ℕ, X ≤ p ∧ (p:ℝ) ≤ 2*X ∧ ∀ z : ℤ,
        (∃ i : ℤ, (p:ℝ)*f z = i) ∧ (∃ j : ℤ, (p:ℝ)*g z = j)) ∧
      ∀ R : Finset ℝ, (R.card:ℝ) ≤ C*X^δ/(1/16)^2 →
        C*((1/16)/X^γ*M^2) < ((E.filter fun e => ¬ ∃ z ∈ R, Near (g e.2-z) (1/(2*X))).card:ℝ) := by
  obtain ⟨u,hl,hr⟩ := exists_between (show δ/2 < min γ (1/20) by
    exact lt_min (by linarith) (by linarith))
  have hi := lt_min_iff.mp hr
  have hp : 0 < u := by linarith
  filter_upwards [choose_scale hp hi.2 he 1 (by decide),
    (tendsto_rpow_atTop (by linarith : 0 < 2*u-δ)).eventually (eventually_ge_atTop (256*C)),
    (tendsto_rpow_atTop (sub_pos.mpr hi.1)).eventually (eventually_gt_atTop (17*C))]
    with X h ha hb
  obtain ⟨w,N,hn,hs,hx,hN,hw,hρ⟩ := h
  refine ⟨w.M,N,w.f 1,w.g 1,w.edges 1,hx,w.unit,hN,hρ _ (by norm_num),
    w.density _ le_rfl,?_,Layout.shared_grid hw _,positive_loss hs hn hw hc ha hb⟩
  intro e hmem
  obtain ⟨h1,h2,h3,h4⟩ := Layout.positive_window hn hmem
  exact ⟨h1,h2,h3,h4,(Layout.gaps hmem).1,(Layout.gaps hmem).2,Layout.exact_at hmem⟩

/-- At δ = 2γ the signed box rules out every exceptional-edge constant
below 33/16 when the arc budget has constant four. Both label functions
use a common grid. The edge density is bounded below by 1/16. -/
theorem signed_endpoint {C : ℝ} (he : ε < 1/20) (hg : 0 < γ) (hu : γ < 1/20)
    (hc : 0 < C) (hC : C < 33/16) :
    ∀ᶠ X : ℝ in atTop, ∃ (M N : ℝ) (f g : ℤ → ℝ) (E : Finset Edge),
      X = M*N ∧ 1 ≤ M ∧ M ≤ N ∧ Dense X M ε (1/16) ∧ Geometry M E ∧
      (1/16)*M^2 ≤ E.card ∧ (∀ e ∈ E, Same (((e.2:ℝ)-e.1)*(g e.2-f e.1)) 0) ∧
      (∃ p : ℕ, X ≤ p ∧ (p:ℝ) ≤ 2*X ∧ ∀ z : ℤ,
        (∃ i : ℤ, (p:ℝ)*f z = i) ∧ (∃ j : ℤ, (p:ℝ)*g z = j)) ∧
      ∀ R : Finset ℝ, (R.card:ℝ) ≤ 4*X^(2*γ)/(1/16)^2 →
        C*((1/16)/X^γ*M^2) < ((E.filter fun e => ¬ ∃ z ∈ R, Near (g e.2-z) (1/(2*X))).card:ℝ) := by
  filter_upwards [choose_scale hg hu he 12 (by decide),
    (tendsto_rpow_atTop hg).eventually (eventually_gt_atTop (C/(33-16*C)))] with X h ha
  obtain ⟨w,N,hn,hs,hx,hN,hw,hρ⟩ := h
  exact ⟨w.M,N,w.f w.origin,w.g w.origin,w.edges w.origin,hx,w.unit,hN,
    hρ _ (by norm_num),Layout.signed_window hn,w.density _ le_rfl,
    fun _ hmem => Layout.exact_at hmem,Layout.shared_grid hw _,
    signed_loss hs hn hw hc ha hC w.origin⟩

end
end
end Collisions.Packing
