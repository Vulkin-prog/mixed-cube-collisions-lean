module

public import MixedCube.LiftCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A uniform bound for all fractions on moduli with no large square divisor -/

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

def table (P : Test) (U D W : ℝ) (q : ℕ) :=
  ∑ d ∈ upto D, ∑ a ∈ signed U, ∑ b ∈ upto U, bill P U a b W d q

theorem table_nn (P : Test) (U D W : ℝ) (q : ℕ) : 0 ≤ table P U D W q :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => bill_nn ..

theorem thin_bound (hu : 1 ≤ U) (ht : Thin V q) (hl : U*V^2 ≤ D) (P : Test) (W : ℝ) :
    price P U W q ≤ table P U D W q := by
  have hp := zero_le_one.trans hu
  have hD : 0 ≤ D := (by positivity : 0 ≤ U*V^2).trans hl
  refine part_le (table_nn ..) fun c hc => ?_
  obtain ⟨d,a,b,hd,hdc,hdu,hs,hr⟩ := thin_class ht hp hc
  obtain ⟨hc₀,hc₁,_⟩ := mem_classes.mp hc
  have hq := Nat.zero_lt_of_lt hc₀
  have h₁ := Nat.pos_of_dvd_of_pos hd hq
  have h₂ := Nat.div_pos (Nat.le_of_dvd hq hd) h₁
  have : NeZero d := ⟨h₁.ne'⟩
  have : NeZero (q/d) := ⟨h₂.ne'⟩
  have hde : d ∈ upto D := (FreeNumerator.mem_upto hD).mpr ⟨h₁,hdu.trans hl⟩
  have hbe : b ∈ upto U := (FreeNumerator.mem_upto hp).mpr hs.2.2
  have hl' : ‖error P W q c‖ ≤ bill P U a b W d q := by
    rw [bill,ite_eq_left ⟨hd,hs⟩]
    have he := error_lift hdc (show c.Coprime (d*(q/d)) by rwa [Nat.mul_div_cancel' hd]) hr W P
    rwa [Nat.mul_div_cancel' hd] at he
  refine hl'.trans ((single_le_sum (f:=fun b => bill P U a b W d q) (fun _ _ => bill_nn ..) hbe).trans ?_)
  refine (single_le_sum (f:=fun a => ∑ b ∈ upto U, bill P U a b W d q)
    (fun _ _ => sum_nonneg fun _ _ => bill_nn ..) (signed_mem hs.2.1)).trans ?_
  exact single_le_sum (f:=fun d => ∑ a ∈ signed U, ∑ b ∈ upto U, bill P U a b W d q)
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => bill_nn ..) hde

theorem Family.sum_table (h : Family P U D W Q A) (ha : 0 ≤ A) (hq : 0 ≤ Q)
    (hu : 1 ≤ U) (hd : 0 ≤ D) :
    ∑ q ∈ box Q, table P U D W q ≤ 3*D*U^2*A := by
  have hp := zero_le_one.trans hu
  unfold table
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ upto D, ∑ _ ∈ signed U, ∑ _ ∈ upto U, A := by
        refine sum_le_sum fun d he => ?_
        rw [sum_comm]
        refine sum_le_sum fun a _ => ?_
        rw [sum_comm]
        exact sum_le_sum fun b _ => h.charge ha hq he a b
    _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]
        calc
          _ ≤ D*(3*U*(U*A)) := by gcongr; exact upto_card hd; exact signed_card hu; exact upto_card hp
          _ = _ := by ring

end
end
end Collisions.Progressions
