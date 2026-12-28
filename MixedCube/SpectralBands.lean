module

public import MixedCube.ConductorLines
public import MixedCube.ShiftedBands
public import KloostermanComplements.ReadDyad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Moving the additive spectrum to a different modulus on an interval -/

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

open FreeNumerator (waveWeight)
open Spectrum Central

theorem coefficient_wave [NeZero p] (q : ℕ) (J : Finset ℕ) (F : ZMod p → ℂ) (k : ℕ) :
    coefficient q J (sampled F) k =
      ∑ z, ft F z * waveWeight q (frac z) J k := by
  have he (m : ℕ) : sampled F m = ∑ z, ft F z * phase (m*frac z) := by
    refine (inversion F m).symm.trans ?_
    exact sum_congr rfl fun z _ => congrArg (ft F z * ·) (by
      simpa only [Int.cast_natCast,additive,phase] using wave_frac z (m:ℤ))
  simp only [coefficient,he,sum_mul,mul_sum,waveWeight]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun m _ => ?_
  rw [mul_sub,FreeNumerator.phase_sub,ray]
  ring

theorem spectral_price [NeZero p] (hx : Logs X Z) (hq : 0 < q) (hb : (q:ℝ) ≤ 2*X)
    (hj : Segment M J) (F : ZMod p → ℂ) :
    ∑ k ∈ range q, ‖coefficient q J (sampled F) k‖ ≤
      Separate.cost F * ((J.card:ℝ)/q + 2*Z) := by
  simp_rw [coefficient_wave]
  refine (sum_le_sum fun k _ => norm_sum_le ..).trans ?_
  rw [sum_comm,Separate.cost,sum_mul]
  refine sum_le_sum fun z _ => ?_
  simp only [norm_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_left (weight_sum hx hq hb hj _) (norm_nonneg _)

theorem bound_entry [NeZero q] [NeZero p] (hx : Logs X Z) (hb : (q:ℝ) ≤ 2*X)
    (ha : IsCoprime (q:ℤ) a) (hj : Segment M J) (hi : Segment N I)
    (F : ZMod p → ℂ) (G : ℕ → ℂ) (D : ℝ) :
    ‖entry a D I J (sampled F) G q‖ ≤ Separate.cost F * ((J.card:ℝ)/q+2*Z) *
      ((1+(q.divisors.card:ℝ)^2)*freeMax G N D q) := by
  have hc := target_unit ha
  have hn : 0 ≤ freeMax G N D q := FreeNumerator.Maximum.nonneg ..
  rw [entry,projected_lines hc]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ k ∈ highSet D q, ‖coefficient q J (sampled F) k‖ *
        ((1+(q.divisors.card:ℝ)^2)*freeMax G N D q) := by
      exact sum_le_sum fun k hk => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (high_line hc hk hi G) (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) (fun _ _ _ => norm_nonneg _)).trans
        (spectral_price hx (NeZero.pos _) hb hj F)) (by positivity)

end
end
end Collisions.Projection
