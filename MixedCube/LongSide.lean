module

public import MixedCube.UnitTransfer
public import FreeNumerator.BoxPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # One free interval against an arbitrary sequence on the complementary dyad -/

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

open FreeNumerator (envelope_nn at_product balancedProductMax delta)
open FreeNumerator.HB (Setup Match)
variable {γ : ℝ}

def freePair (N : ℝ) (G : ℕ → ℂ) (J : Finset ℕ) :=
  combine (onSet (box N) G) (onSet J 1)

theorem free_pair (hM : 0 ≤ M) (hN : 0 ≤ N) (hj : Segment M J) (hq : 0 < q)
    (hc : c.Coprime q) (G : ℕ → ℂ) :
    ‖error (freePair N G J) 1 q c‖ ≤ balancedProductMax M N G q := by
  have hw : (FreeNumerator.Trial.mk c 0 (box N) J).Ok M N q := ⟨hc,Segment.all N,hj⟩
  have he := at_product hq hw G (by positivity : 0 ≤ 4*M*N)
  refine le_trans (le_of_eq ?_) he
  rw [principal hq hc,freePair,combine_apply,onSet_apply,FreeNumerator.product]
  congr 1
  refine sum_congr rfl fun n hn => congrArg (G n * ·) ?_
  have hi : J.filter (fun m : ℕ => (m:ℝ)*n ≤ 4*M*N) = J := by
    refine filter_true_of_mem fun m hm => ?_
    have h := mul_le_mul (((inside hM).mp (hj.sub hm)).2) (((inside hN).mp hn).2)
      (by positivity) (by positivity)
    linarith
  rw [onSet_apply]
  dsimp only
  rw [hi]
  exact sum_congr rfl fun m _ => by rw [Pi.one_apply,one_mul,mul_comm n]

theorem free_all (h : Setup x α θ γ η L) (hp : Match x α M N)
    (hq : 0 ≤ Q) (hX : 2*Q ≤ x^θ) (hj : Segment M J) (hg : l2 (box N) G ≤ √N) :
    All (freePair N G J) Q 1 (L^28*x^(1-γ)) := by
  have hn := hp.first
  have hm := h.mone hp
  refine ⟨balancedProductMax M N G,fun _ _ => envelope_nn ..,?_,
    fun _ hq' _ hc => free_pair (by linarith) (by linarith) hj (in_box hq') hc G⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => envelope_nn ..))
    (h.sum_price hp hg)
  intro q hq'
  exact (FreeNumerator.mem_upto (zero_le_one.trans h.qone)).mpr
    ⟨in_box hq',(((inside hq).mp hq').2).trans hX⟩

end
end
end Collisions.Progressions
