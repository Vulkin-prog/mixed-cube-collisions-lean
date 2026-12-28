module

public import MixedCube.ConductorSieve
public import KloostermanComplements.IndependentBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A class maximum over the entire unit group and a variable conductor threshold -/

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

open FreeNumerator.Conduct (twistI chare chare_nn in_window window one_dyad)
open FreeNumerator (cover cover_mem cover_pos)

def All (P : Test) (Q W B : ℝ) :=
  ∃ E : ℕ → ℝ, (∀ q ∈ box Q, 0 ≤ E q) ∧ (∑ q ∈ box Q, E q) ≤ B ∧
    ∀ q ∈ box Q, ∀ c : ℕ, c.Coprime q → ‖error P W q c‖ ≤ E q

theorem All.cost (h : All P Q W B) (U : ℝ) : cost P U W Q ≤ B := by
  obtain ⟨_,he,hb,h⟩ := h
  exact (sum_le_sum (fun q hq => part_le (he q hq)
    (fun c hc => h q hq c (mem_classes.mp hc).2.1))).trans hb

theorem small_q (hx : Logs X Z) (hq : 0 < Q) (hu : Q ≤ X)
    (hm : 1 ≤ M) (hn : 1 ≤ N) (h : Room K W (2*Q) M N)
    (hf : Point M A F) (hg : Point N A G) :
    All (pair M N F G) Q W (6*Z^7*A^2*M*N/K) := by
  have hp := h.pos
  have hz := hx.pos
  by_cases hh : 1 ≤ 2*Q
  · refine ⟨charge (pair M N F G) (window W (2*Q)),fun _ _ => charge_nn ..,?_,?_⟩
    · exact (sieve hx hq hu hm hn h hh (by linarith) (A:=2*A^2) (by positivity)
        (dyad_energy (by linarith) hf) (dyad_energy (by linarith) hg)).trans_eq (by ring)
    intro q hq' c hc
    have : NeZero q := ⟨(in_box hq').ne'⟩
    exact error_top hc (((inside hq.le).mp hq').2) W _
  have hem (q : ℕ) (h : q ∈ box Q) : False :=
    hh ((show (1:ℝ) ≤ q by exact_mod_cast in_box h).trans (((inside hq.le).mp h).2))
  exact ⟨fun _ => 0,fun _ _ => le_rfl,by rw [sum_const_zero];positivity,
    fun _ h => (hem _ h).elim⟩

theorem change_q (hx : Logs X Z) (hq : 0 < Q) (hu : Q ≤ X)
    (hm : 1 ≤ M) (hn : 1 ≤ N) (h : Room K W D M N)
    (hd : 1 ≤ D) (hdx : D ≤ 2*X) (he : W ≤ D)
    (hf : Point M A F) (hg : Point N A G) (U : ℝ) :
    cost (pair M N F G) U W Q ≤ cost (pair M N F G) U D Q + 6*Z^7*A^2*M*N/K := by
  refine le_trans (b := ∑ q ∈ box Q, (price (pair M N F G) U D q +
    charge (pair M N F G) (window W D) q)) ?_ ?_
  · refine sum_le_sum fun q hq => part_le (add_nonneg (part_nn ..) (charge_nn ..)) ?_
    have : NeZero q := ⟨(in_box hq).ne'⟩
    exact fun _ hc => (error_change (mem_classes.mp hc).2.1 he _).trans
      (add_le_add (le_part hc) le_rfl)
  rw [sum_add_distrib]
  exact add_le_add le_rfl ((sieve hx hq hu hm hn h hd hdx (A:=2*A^2) (by positivity)
    (dyad_energy (by linarith) hf) (dyad_energy (by linarith) hg)).trans_eq (by ring))

end
end
end Collisions.Progressions
