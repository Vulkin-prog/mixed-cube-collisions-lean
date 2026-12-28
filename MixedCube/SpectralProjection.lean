module

public import MixedCube.FreeRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A projection estimate for arbitrary cyclic data of small additive mass -/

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

open FreeNumerator (freeRate)
open Central

def charge (Q N M D H A Z : ℝ) :=
  H*(2*M/Q+2*Z)*(1+Z^2)*(2*Z*Q*N*A*freeRate Q N D)

/-- The first input, target residue and two subintervals can vary with q. -/
theorem spectral_projection [NeZero p] (hx : Logs X Z) (hr : Free Q N D Z)
    (hq : 0 < Q) (hQ : Q ≤ X) (hn : 0 < N) (hm : 0 < M) (hd : 0 < D)
    (ht : ∀ q ∈ box Q, tau q ≤ Z) (hA : 0 ≤ A) (hg : ∀ n ∈ box N, ‖G n‖ ≤ A)
    {T : Finset ℕ} (hs : T ⊆ box Q) (a : ℕ → ℤ) (ha : ∀ q ∈ T, IsCoprime (q:ℤ) (a q))
    (I J : ℕ → Finset ℕ) (hi : ∀ q ∈ T, Segment N (I q)) (hj : ∀ q ∈ T, Segment M (J q))
    (F : ℕ → ZMod p → ℂ) (hH : 0 ≤ H) (hf : ∀ q ∈ T, Separate.cost (F q) ≤ H) :
    ∑ q ∈ T, ‖entry (a q) D (I q) (J q) (sampled (F q)) G q‖ ≤ charge Q N M D H A Z := by
  have hz := hx.pos
  have hp (q) : 0 ≤ freeMax G N D q := FreeNumerator.Maximum.nonneg ..
  have hc : ∑ q ∈ T, freeMax G N D q ≤ 2*Z*Q*N*A*freeRate Q N D :=
    (sum_le_sum_of_subset_of_nonneg hs (fun q _ _ => hp q)).trans
      (free_l1 hr hq hn hd hz hA hg)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc
    (by positivity : 0 ≤ H*(2*M/Q+2*Z)*(1+Z^2)))
  rw [mul_sum]
  refine sum_le_sum fun q h => ?_
  have hb := hs h
  have hq' := in_box hb
  have : NeZero q := ⟨hq'.ne'⟩
  have hv := (inside hq.le).mp hb
  have hJ : ((J q).card:ℝ) ≤ 2*M :=
    (Nat.cast_le.mpr (card_le_card (hj q h).1)).trans (box_len hm.le)
  have := hp q
  have hu : 0 ≤ Separate.cost (F q) := sum_nonneg fun _ _ => norm_nonneg _
  have he : (q.divisors.card:ℝ) ≤ Z := ht q hb
  refine (bound_entry hx (by linarith : (q:ℝ) ≤ 2*X) (ha q h) (hj q h) (hi q h)
    (F q) G D).trans ?_
  rw [← mul_assoc]
  have := hf q h
  have := hv.1.le
  gcongr

theorem spectral_box [NeZero p] (hx : Logs X Z) (hr : Free Q N D Z)
    (hq : 0 < Q) (hQ : Q ≤ X) (hn : 0 < N) (hm : 0 < M) (hd : 0 < D)
    (ht : ∀ q ∈ box Q, tau q ≤ Z) (hA : 0 ≤ A) (hg : ∀ n ∈ box N, ‖G n‖ ≤ A)
    (hf : Separate.cost F₀ ≤ H) (a : ℤ) :
    discrepancy a D Q (box N) (box M) (sampled F₀) G ≤ charge Q N M D H A Z :=
  spectral_projection hx hr hq hQ hn hm hd ht hA hg (filter_subset _ _) (fun _ => a)
    (fun _ h => (mem_filter.mp h).2) (fun _ => box N) (fun _ => box M)
    (fun _ _ => Segment.all _) (fun _ _ => Segment.all _) (fun _ => F₀)
    ((sum_nonneg fun _ _ => norm_nonneg _).trans hf) (fun _ _ => hf)

end
end
end Collisions.Projection
