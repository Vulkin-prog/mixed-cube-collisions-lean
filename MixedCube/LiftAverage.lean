module

public import MixedCube.ClassCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A positive majorant independent of the chosen lift -/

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

def twisted (P : Test) (χ : DC d) := weighted P (fun n => χ n)

def average (P : Test) (a : ℤ) (b : ℕ) (W : ℝ) (d m : ℕ) :=
  (d.totient:ℝ)⁻¹ * ∑ χ : DC d, common (twisted P χ) a b (W/χ.conductor) m

theorem average_nn (P : Test) (a : ℤ) (b : ℕ) (W : ℝ) (d m : ℕ) :
    0 ≤ average P a b W d m :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => common_nn ..)

theorem error_crt [NeZero d] [NeZero m] (hd : d.Coprime m)
    (hc : c.Coprime (d*m)) (W : ℝ) (P : Test) :
    error P W (d*m) c = (d.totient:ℂ)⁻¹ *
      ∑ χ : DC d, conj (χ c) * error (twisted P χ) (W/χ.conductor) m c := by
  have he : chiDelta W (d*m) c = (d.totient:ℂ)⁻¹ •
      ∑ χ : DC d, conj (χ c) • ((fun n : ℕ => χ n) * chiDelta (W/χ.conductor) m c) := by
    funext n
    simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Pi.mul_apply,delta_crt hd hc,zeta,mul_assoc]
  simp only [error,he,map_smul,map_sum,smul_eq_mul,twisted,weighted_apply]
  rfl

theorem error_common [NeZero q] (hc : c.Coprime q) (hb : Represents q c a b₀)
    (P : Test) (W : ℝ) : ‖error P W q c‖ = common P a b₀ W q := by
  have he := funext (scale_delta hc hb.1 hb.2 W)
  rw [common,ite_eq_left ⟨hb.unit hc,hb.1⟩,error,he]

theorem error_lift [NeZero d] [NeZero m] (hd : d.Coprime m)
    (hc : c.Coprime (d*m)) (hb : Represents m c a b₀) (W : ℝ) (P : Test) :
    ‖error P W (d*m) c‖ ≤ average P a b₀ W d m := by
  rw [error_crt hd hc,norm_mul,norm_inv,Complex.norm_natCast,average]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (sum_le_sum fun χ _ => ?_))
    (by positivity)
  rw [norm_mul,Complex.norm_conj,← error_common (Nat.coprime_mul_iff_right.mp hc).2 hb]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

end
end
end Collisions.Progressions
