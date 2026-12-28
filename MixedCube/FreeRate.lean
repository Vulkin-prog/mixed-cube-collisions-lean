module

public import MixedCube.SpectralBands
public import KloostermanComplements.BandSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # An L-one estimate for the largest incomplete inverse sum at each modulus -/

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

def Free (Q N D Z : ℝ) :=
  ∀ G, √(∑ q ∈ box Q, freeMax G N D q ^ 2) ≤ Z * √(Q*N) * l2 (box N) G * freeRate Q N D

theorem free_eventually (he : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ {Q N D}, 1 ≤ Q → 1 ≤ N → 0 < D →
      2*Q*N ≤ Y^4 → Free Q N D (Y^ε) := by
  obtain ⟨C,hC,h⟩ := FreeNumerator.thm_2_1 (show 0 < ε/8 by positivity)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    eventually_rpow_dominates C (show ε/2 < ε by linarith)] with Y hy hc
  intro Q N D hq hn hd hu G
  have hp := zero_lt_one.trans_le hq
  have hnp := zero_lt_one.trans_le hn
  have hr := FreeNumerator.freeRate_pos hp hnp hd
  have ht := FreeNumerator.l2_nn (box N) G
  refine (h hq hn hd G).trans ?_
  have h₁ : C*(2*Q*N)^(ε/8) ≤ Y^ε := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      hu (by positivity : 0 ≤ ε/8)) (by linarith : 0 ≤ C)) ?_
    rw [← Real.rpow_natCast_mul hy.le,show ((4:ℕ):ℝ)*(ε/8) = ε/2 by norm_num;ring]
    exact hc
  gcongr

theorem free_l1 (hr : Free Q N D Z) (hq : 0 < Q) (hn : 0 < N) (hd : 0 < D)
    (hz : 0 < Z) (ha : 0 ≤ A) (hg : ∀ n ∈ box N, ‖G n‖ ≤ A) :
    ∑ q ∈ box Q, freeMax G N D q ≤ 2*Z*Q*N*A*freeRate Q N D := by
  have ht := FreeNumerator.freeRate_pos hq hn hd
  have hG := dyad_energy hn.le hg
  have hc : (∑ q ∈ box Q, freeMax G N D q)^2 ≤
      (2*Q)*(∑ q ∈ box Q, freeMax G N D q^2) := by
    have hh := sum_mul_sq_le_sq_mul_sq (box Q) (fun _ => (1:ℝ)) (freeMax G N D)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (box_len hq.le) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  have he := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hr G) 2
  rw [Real.sq_sqrt (by positivity),mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at he
  refine hc.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans ?_)
  calc
    _ ≤ 2*Q*(Z^2*(Q*N)*(N*(2*A^2))*freeRate Q N D^2) := by gcongr
    _ = _ := by ring

end
end
end Collisions.Projection
