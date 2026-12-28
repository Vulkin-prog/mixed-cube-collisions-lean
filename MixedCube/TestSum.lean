module

public import MixedCube.TestAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Controlling the moving class maximum before summing on moduli -/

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


theorem price_sum (P : ι → Test) (s : Finset ι) (U W : ℝ) (q : ℕ) :
    price (∑ i ∈ s, P i) U W q ≤ ∑ i ∈ s, price (P i) U W q := by
  refine part_le (sum_nonneg fun _ _ => part_nn ..) fun c hc => ?_
  rw [error,LinearMap.sum_apply]
  exact (norm_sum_le ..).trans (sum_le_sum fun i _ => le_part hc)

theorem cost_sum (P : ι → Test) (s : Finset ι) (U W Q : ℝ) :
    cost (∑ i ∈ s, P i) U W Q ≤ ∑ i ∈ s, cost (P i) U W Q := by
  unfold cost
  rw [sum_comm (s:=s)]
  exact sum_le_sum fun _ _ => price_sum ..

theorem cost_total {D : ι → Test} (h : ∀ i ∈ s, cost (D i) U W Q ≤ A) :
    cost (∑ i ∈ s, D i) U W Q ≤ s.card*A := by
  refine (cost_sum ..).trans ((sum_le_sum h).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]

theorem cost_smul (P : Test) (z : ℂ) (U W Q : ℝ) :
    cost (z • P) U W Q ≤ ‖z‖ * cost P U W Q := by
  rw [cost,cost,mul_sum]
  refine sum_le_sum fun q _ => part_le (mul_nonneg (norm_nonneg _) (part_nn ..)) fun c hc => ?_
  rw [error,LinearMap.smul_apply,smul_eq_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (le_part hc) (norm_nonneg _)

theorem cost_add (P R : Test) (U W Q : ℝ) :
    cost (P+R) U W Q ≤ cost P U W Q + cost R U W Q := by
  rw [cost,cost,cost,← sum_add_distrib]
  refine sum_le_sum fun q _ => part_le (add_nonneg (part_nn ..) (part_nn ..)) fun c hc => ?_
  rw [error,LinearMap.add_apply]
  exact (norm_add_le ..).trans (add_le_add (le_part hc) (le_part hc))

theorem cost_nonneg (P : Test) (U W Q : ℝ) : 0 ≤ cost P U W Q :=
  sum_nonneg fun _ _ => part_nn ..

theorem cost_mono (h : U ≤ V) : cost P U W Q ≤ cost P V W Q :=
  sum_le_sum fun _ _ => price_mono h

theorem cost_absolute (hQ : 0 ≤ Q) (hB : 0 ≤ B)
    (h : ∀ q ∈ box Q, ∀ c ∈ Classes q U, ‖error P W q c‖ ≤ B) :
    cost P U W Q ≤ 2*Q*B := by
  refine (sum_le_sum (fun q hq => part_le hB (h q hq))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (FreeNumerator.card_box hQ) hB

end
end
end Collisions.Progressions
