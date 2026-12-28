module

public import MixedCube.CyclicCoefficient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Fourier control on a complete dyad and the nonuniform projection -/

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

open Central

theorem interval_coeff [NeZero p] (hx : Logs X Z) (hp : (p:ℝ) ≤ 2*X) (hj : Segment M J)
    (hu : (J.card:ℝ) ≤ p) (hF : gowersNorm 3 F₀ ≤ T) (ξ : ℝ) :
    ‖∑ m ∈ J, sampled F₀ m * phase (-ξ*m)‖ ≤ T * p * (3*Z) := by
  have ht := (gowersNorm_nonneg 2 F₀).trans hF
  have hh := NeZero.pos p
  have hw := weight_sum hx hh hp hj ξ
  rw [← FreeNumerator.sum_val] at hw
  rw [read_shift]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ z : ZMod p, T * p * ‖FreeNumerator.waveWeight p ξ J z.val‖ := by
      refine sum_le_sum fun z _ => ?_
      rw [norm_mul,norm_mul,Complex.norm_natCast,RCLike.norm_conj,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((ft_u _ _).trans hF) (by positivity)) (norm_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hw.trans (by
        linarith [div_le_one_of_le₀ hu (Nat.cast_nonneg _),hx.one])) (by positivity)

theorem residual_projection [Fact p.Prime] (hx : Logs X Z) (hq : 0 < Q) (hn : 0 < N)
    (ht : ∀ q ∈ box Q, tau q ≤ Z) (hw : 1 ≤ W)
    (ha : 0 < A) (hg : ∀ n ∈ box N, ‖G n‖ ≤ A)
    (hm : 0 < M) (hp : 10*M < p) (hp' : (p:ℝ) < 20000*M) (hu : (p:ℝ) ≤ 2*X)
    (hb : 1 ≤ B) (hf : ∀ i, ‖F₀ i‖ ≤ B) (hF : gowersNorm 3 F₀ ≤ T)
    (hr : RawCriterion M N Q T L a) :
    discrepancy a W Q (box N) (box M) (sampled F₀) G ≤
      B*A*L + 4*N*A*(T*p*(3*Z))*Z^2*W^2 := by
  have ht' := (gowersNorm_nonneg 2 F₀).trans hF
  have := hx.pos
  exact (projected_total hq hn hx.pos.le ht hw ha.le hg (by positivity)
    (interval_coeff hx hu (Segment.all M) ((box_len hm.le).trans (by linarith)) hF) a).trans
    (add_le_add (hr.bound hm hn hq hp hp' hb hf hF ha hg) le_rfl)

end
end
end Collisions.Projection
