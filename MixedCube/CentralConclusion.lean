module

public import MixedCube.TripleSupremum
public import KloostermanComplements.CentralTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Theorem 6.1 for lists of arbitrary signed representatives -/

namespace Collisions.Projection
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto denom den_pos den_dvd ray ch recPhase l2 Ksum
  freeMax highSet)
open FreeNumerator.Conduct (pool mem_pool project coef mem_pos complete chiDelta zeta)
open DirichletCharacter

variable {ι κ : Type*} {p q c d j k l r i w z f m n h D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ : ℝ} {a b e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {F₀ G₀ : ZMod p → ℂ} {s : Finset ι} {v₁ v₂ : ι → ℂ}

open Bilinear Central
open FreeNumerator (freeRate primary)

theorem mild_point (hu : Mild B k U u) (hc : 1 ≤ B) (hp : 0 ≤ U) (hU : 2*U ≤ Y^4)
    (h : B*Sampling.overhead Y^k ≤ Z) : Point U Z u := by
  intro i hi
  have he := Sampling.tau_le (((inside hp).mp hi).2.trans hU)
  exact (hu i hi).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) he k) (zero_le_one.trans hc)).trans h)

theorem Frame.inputs (h₀ : Frame ρ Y Z M N Q) (hB : 1 ≤ B) (hh : B*Sampling.overhead Y^k ≤ Z)
    (hU : M^(2/15:ℝ) ≤ U) (hV : M^(2/15:ℝ) ≤ V) (he : U*V = M)
    (hu : Mild B k U u) (hv : Mild B k V v) (hg : Mild B k N G) :
    Point U Z u ∧ Point V Z v ∧ Point N Z G := by
  have hu₀ := h₀.factor_one hU
  have hv₀ := h₀.factor_one hV
  have hp := zero_le_one.trans hu₀
  have hp' := zero_le_one.trans hv₀
  have hm := h₀.mone
  have hn := h₀.none
  have hm' := le_mul_of_one_le_right h₀.mp.le hn
  have hul := (le_mul_of_one_le_right hp hv₀).trans (he.le.trans hm')
  have hvl := (le_mul_of_one_le_left hp' hu₀).trans (he.le.trans hm')
  have hnl := le_mul_of_one_le_left h₀.np.le hm
  exact ⟨mild_point hu hB hp (by linarith [h₀.eight]) hh,
    mild_point hv hB hp' (by linarith [h₀.eight]) hh,
    mild_point hg hB h₀.np.le (by linarith [h₀.eight,h₀.np]) hh⟩

theorem theorem_6_1 (hp : 0 < ρ) (hr : ρ < 1/2) (B : ℝ) (k : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ {U V M N Q : ℝ} {S : Finset ℤ} {u v G : ℕ → ℂ},
      Sizes ρ Y B M N Q → U*V = M → M^(2/15:ℝ) ≤ U → M^(2/15:ℝ) ≤ V →
      Mild B k U u → Mild B k V v → Mild B k N G →
      (S.card:ℝ) ≤ Y^(beta ρ/2) → (∀ a ∈ S, Target B M N a) →
      ∑ q ∈ box Q, ∑ a ∈ S with IsCoprime (q:ℤ) a, maximum q a (low M) U V N u v G ≤
        Y^(2-beta ρ/2) := by
  filter_upwards [ready hp hr,Sampling.absorb B k (loss_pos hr),
    (tendsto_rpow_atTop (loss_pos hr)).eventually (eventually_ge_atTop B)] with Y h hi hc
  intro U V M N Q S u v G hs he hU hV hu hv hg hs' ha
  have H : Frame ρ Y (Y^loss ρ) M N Q := ⟨h,widen h.pos hs hc⟩
  obtain ⟨hu₁,hv₁,hg₁⟩ := H.inputs hs.constant hi hU hV he hu hv hg
  have ha₁ : ∀ a ∈ S, Target (Y^loss ρ) M N a := fun a hh =>
    ⟨(ha a hh).1,(ha a hh).2.trans (mul_le_mul_of_nonneg_right hc (mul_pos hs.m hs.n).le)⟩
  refine (H.sum_over hU hV he hu₁ hv₁ hg₁ ha₁).trans ?_
  have hY := h.pos
  exact (mul_le_mul_of_nonneg_left H.spent (Nat.cast_nonneg S.card)).trans
    ((mul_le_mul_of_nonneg_right hs' (by positivity)).trans_eq (by
      rw [← Real.rpow_add hY];congr 1;ring))

end
end
end Collisions.Projection
