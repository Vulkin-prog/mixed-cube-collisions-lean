module

public import MixedCube.SingleProduct
public import MixedCube.RemoveDiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The finite and asymptotic forms of Theorem 1.1 -/

namespace Collisions.Labels
open Finset Complements Graph Pairs Filter
open scoped Classical

@[expose] public section
noncomputable section

variable {M N R T b : ℝ} {S : Finset ℤ} {E F : Finset Edge} {p d : ℕ}
  {f g : ℤ → ℝ} {Q : Edge → ℕ} {i w : ℚ} {e : Edge}


theorem collisions (h : Stage M N R T b f g E Q S p) :
    goalSize M R T ≤ (offDiag S g).card := by
  obtain ⟨i,hi,hu,he⟩ := h.dominant
  have hm := h.scale.mp;have ht := h.scale.tp;have hr := h.scale.rp
  have hh := h.sub_moment (i := i) (Subset.refl _) (Or.inl le_rfl)
  have he' := hh.trans (mul_le_mul_of_nonneg_left
    (saved_envelope h.scale h.limits i.den_pos hi hu _) (by positivity))
  have geo : Geometry M (piece (chosen M R T E) (product E Q b) i) :=
    h.geo.sub ((filter_subset _ _).trans chosen_edges)
  have hz := (pow_le_pow_left₀ (by positivity) he 2).trans
    ((mass_moment h.scale.m1 geo).trans (mul_le_mul_of_nonneg_left he' (by positivity)))
  have ha := force_energy h.scale hz
  linarith [diagonal S g,h.box.card,below_goal h.scale]

theorem finite_labels (h : Scale M N R T) (hp : Limits M N R T p)
    (geo : Geometry M E) (mass : M^2/R ≤ E.card) (test : TestEdges N b f g E)
    (box : Box M S) (hg : Grid S p g) (hs : ∀ e ∈ E, e.2 ∈ S) :
    M^2/(T^14*R^2) ≤ (offDiag S g).card := by
  obtain ⟨Q,hQ⟩ := open_data h geo test mass
  exact collisions (Q := Q) (E := E) (b := b) (f := f) (p := p) ⟨hQ,hp,box,hg,hs⟩

/-- Theorem 1.1. The error may be 4/N. Both vertex sets can lie in the
larger signed interval. Only the right labels must lie on the grid.
The counted ordered pairs have distinct vertices. -/
theorem theorem_1_1 {ε δ C : ℝ} (he : 0 < ε) (hd : 0 < δ) (hc : 1 ≤ C) :
    ∀ᶠ X : ℝ in atTop, ∀ (M N ρ b : ℝ) (p : ℕ) (f g : ℤ → ℝ)
      (S : Finset ℤ) (E : Finset Edge), X = M*N → 1 ≤ M → M ≤ N →
      0 < ρ → ρ ≤ 1 → Dense X M ε ρ → Comparable X C p →
      Geometry M E → ρ*M^2 ≤ E.card → TestEdges N b f g E →
      Box M S → Grid S p g → (∀ e ∈ E, e.2 ∈ S) →
      ρ^2*M^2/X^δ ≤ (offDiag S g).card := by
  let v := min (ε/1024) (δ/14)
  have hp : 0 < v := by unfold v; positivity
  have ha : 1024*v ≤ ε := by unfold v;linarith [min_le_left (ε/1024) (δ/14)]
  have hb : v*14 ≤ δ := by unfold v;linarith [min_le_right (ε/1024) (δ/14)]
  filter_upwards [eventual_scale hp ha,eventual_parameters hc hp] with X hz hP
    M N ρ b p f g S E hx hm hn hr hu hρ hc' geo mass test box hg hs
  have h := hz M N ρ hx hm hn hr hu hρ
  have lim : Limits M N (1/ρ) (X^v) p := by
    refine hP M N _ _ p hx hm h.n1 ?_ ((limits_upper h).trans_eq hx.symm)
      ?_ ((limits_small h).trans_eq hx.symm) hc'
    all_goals exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.one) (one_le_pow₀ h.density)
  have he' : M^2/(1/ρ) ≤ E.card := by rwa [one_div,div_inv_eq_mul,mul_comm]
  refine le_trans ?_ (finite_labels h lim geo he' test box hg hs)
  have hX : 1 ≤ X := hx.symm ▸ h.budget.scale
  have hxp := zero_lt_one.trans_le hX
  have ht : (X^v)^14 ≤ X^δ := rpow_cost hX (by norm_num;exact hb)
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) ht).trans_eq ?_
  field_simp

end
end
end Collisions.Labels
