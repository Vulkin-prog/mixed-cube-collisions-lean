module

public import MixedCube.LiftAverage
public import KloostermanComplements.DivisorPartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # One dyad and one twist for each reduced modulus -/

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

def bill (P : Test) (U : ℝ) (a : ℤ) (b : ℕ) (W : ℝ) (d q : ℕ) :=
  if d ∣ q ∧ Small U a b then average P a b W d (q/d) else 0

def Family (P : Test) (U D W Q A : ℝ) :=
  ∀ d ∈ upto D, ∀ {a : ℤ} {b : ℕ}, Small U a b → ∀ χ : DC d,
    ∑ m ∈ box (Q/d), common (twisted P χ) a b (W/χ.conductor) m ≤ A

theorem bill_nn (P : Test) (U : ℝ) (a : ℤ) (b : ℕ) (W : ℝ) (d q : ℕ) :
    0 ≤ bill P U a b W d q := by
  unfold bill;split
  · exact average_nn ..
  exact le_rfl

theorem Family.base (h : Family P U D W Q A) (hd : d ∈ upto D) (hs : Small U a b₀) :
    ∑ m ∈ box (Q/d), average P a b₀ W d m ≤ A := by
  have hp := (mem_Ioc.mp hd).1
  have : NeZero d := ⟨hp.ne'⟩
  have hv : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp
  unfold average
  rw [← mul_sum,sum_comm, inv_mul_le_iff₀ hv]
  refine (sum_le_sum (fun χ _ => h d hd hs χ)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,card_dc]

theorem Family.charge (h : Family P U D W Q A) (ha : 0 ≤ A) (hq : 0 ≤ Q)
    (hd : d ∈ upto D) (a : ℤ) (b : ℕ) :
    ∑ q ∈ box Q, bill P U a b W d q ≤ A := by
  by_cases hs : Small U a b
  · have hp := (mem_Ioc.mp hd).1
    have he : (∑ q ∈ box Q with d ∣ q, average P a b W d (q/d)) =
        ∑ m ∈ box (Q/d), average P a b W d (d*m/d) :=
      Model.slab_multiples hq hp (fun q => average P a b W d (q/d))
    simp only [Nat.mul_div_cancel_left _ hp,sum_filter] at he
    simp only [bill,hs,and_true,he]
    exact h.base hd hs
  simpa only [bill,hs,and_false,ite_false,sum_const_zero] using ha

end
end
end Collisions.Progressions
