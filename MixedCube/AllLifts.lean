module

public import MixedCube.LiftBudgetMore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Transferring a uniform common-fraction bound to the class maximum -/

namespace Collisions.Progressions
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

variable {ι κ : Type*} {p q c d b₀ l₀ m₀ n₀ t₀ j k l r i w z f m n h D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ : ℝ} {a b e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {F₀ G₀ : ZMod p → ℂ} {s : Finset ι} {v₁ v₂ : ι → ℂ}

open Complements.Central
variable {b₁ d₁ t x₀ a₀ e₀ : ℕ} {x y : ℝ} {S₀ : Finset ℤ}
    {f₁ f₂ : ℕ → ℂ} {χ₁ χ₂ : DC d} {ψ₁ ψ₂ : DC m}

variable {P P' : Test} {v₀ : ℕ → ℕ} {u₀ : ι → ℕ}

theorem Family.all_lifts (h : Family P U D W Q A) (ha : 0 ≤ A) (hq : 0 ≤ Q)
    (hu : 1 ≤ U) (hv : 0 < V) (hl : U*V^2 ≤ D) (hb : 0 ≤ B)
    (he : ∀ q ∈ box Q, ∀ c : ℕ, c.Coprime q → ‖error P W q c‖ ≤ B) :
    cost P U W Q ≤ 3*D*U^2*A + 4*Q/V * B := by
  have hp := zero_le_one.trans hu
  have hd := (by positivity : 0 ≤ U*V^2).trans hl
  refine le_trans (b := ∑ q ∈ box Q, (table P U D W q + if ¬Thin V q then B else 0)) ?_ ?_
  · refine sum_le_sum fun q hq' => ?_
    by_cases ht : Thin V q
    · simpa only [ite_eq_right (not_not.mpr ht),add_zero] using thin_bound hu ht hl P W
    rw [ite_eq_left ht]
    exact (part_le hb (fun _ hc => he q hq' _ (mem_classes.mp hc).2.1)).trans
      (le_add_of_nonneg_left (table_nn ..))
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  exact add_le_add (h.sum_table ha hq hu hd) (mul_le_mul_of_nonneg_right
    (large_squares hq hv) hb)

theorem Family.of_common (hd : 1 ≤ D) (hq : 0 < Q) (hw : 0 ≤ W)
    (h : ∀ d ∈ upto D, ∀ χ : DC d, ∀ a b, Small U a b →
      ∀ R T, Q/D ≤ R → R ≤ Q → W/D ≤ T → T ≤ W →
        ∑ m ∈ box R, common (twisted P χ) a b T m ≤ A) :
    Family P U D W Q A := by
  intro d hd' a b ha χ
  have hd₀ := zero_le_one.trans hd
  obtain ⟨hp,hh⟩ := (FreeNumerator.mem_upto hd₀).mp hd'
  have : NeZero d := ⟨hp.ne'⟩
  have hp' : (1:ℝ) ≤ d := by exact_mod_cast hp
  have ht : (1:ℝ) ≤ χ.conductor := by
    exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hm := Nat.le_of_dvd hp χ.conductor_dvd_level
  exact h d hd' χ a b ha _ _ (by gcongr)
    (div_le_self hq.le hp') (div_le_div_of_nonneg_left hw (zero_lt_one.trans_le ht)
      ((Nat.cast_le.mpr hm).trans hh)) (div_le_self hw ht)

end
end
end Collisions.Progressions
