module

public import MixedCube.DualWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Preserving the divisor price in the dual estimate -/

namespace Collisions.Mass
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter MeasureTheory
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance PrimeVariance.LargeSieve PrimeVariance.Height

variable {p R q d l r i j g k w z : ℕ} {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ} {s : Band} {f : Frequency}
    {Y : Series ι} {t u v y : ℝ} {J : ℕ} {P : Finset Frequency}

variable {τ Λ : ℕ → ℝ}


def sliceMass (Y : Series ι) (w d : ℕ) (T : ℝ) :=
  ∑ f ∈ group d, amount T (restricted Y w f)

theorem slice_decompose (hu : 0 < U) (hv : 0 < V) (hw : 0 < w)
    (a b : ℤ → ℂ) (k : ℕ) (T : ℝ) :
    (w:ℝ)*sliceMass (input U V a b) w k T ≤
    ∑ d ∈ w.divisors, pairNorm U V d (w/d) (depleted a d (w/d)) (scaled b (w/d)) (group k) T := by
  let G (d : ℕ) (f : Frequency) (t : ℝ) :=
    scalarPhase w t * (side U d (depleted a d (w/d)) f t *
      side V (w/d) (scaled b (w/d)) f t)
  have hc (d : ℕ) (f : Frequency) : Continuous (G d f) :=
    (scalar_continuous _).mul ((side_continuous ..).mul (side_continuous ..))
  unfold sliceMass pairNorm
  rw [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun f _ => ?_
  rw [show restricted (input U V a b) w f = (fun t => ∑ d ∈ w.divisors, G d f t) from
    funext (factor_restricted hu.le hv.le hw a b f)]
  refine (mul_le_mul_of_nonneg_left (amount_sum T _ _ fun d _ => hc d f)
    (Nat.cast_nonneg w)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun d _ => ?_
  exact (mul_le_mul_of_nonneg_left (amount_product (scalar_continuous w)
    ((side_continuous ..).mul (side_continuous ..)) (fun t => (scalar_norm w t).le) T)
      (Nat.cast_nonneg w)).trans_eq (by field_simp;rfl)

theorem weighted_slice (hu : 0 < U) (hv : 0 < V)
    (ha : ∀ i ∈ dyad U, ‖a i‖ ≤ 1) (hb : ∀ j ∈ dyad V, ‖b j‖ ≤ 1)
    (hl : controlled U r R τ Λ) (hr : controlled V r R τ full)
    (hn : ∀ k ∈ Icc 1 R, 0 ≤ Λ k)
    (hw : w ∈ Icc 1 r) :
    (∑ k ∈ Icc 1 R, Λ k*(w*sliceMass (input U V a b) w k (τ k))) ≤
      w.divisors.card*gridCost := by
  have ha' : SequenceBound U a 0 0 1 := ⟨hu,by simpa using hu.le,ha⟩
  have hb' : SequenceBound V b 0 0 1 := ⟨hv,by simpa using hv.le,hb⟩
  refine le_trans (sum_le_sum (fun k hk =>
    mul_le_mul_of_nonneg_left (slice_decompose hu hv (mem_Icc.mp hw).1 a b k (τ k)) (hn k hk))) ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine le_trans (sum_le_sum (g := fun _ => gridCost) ?_) (by rw [sum_const,nsmul_eq_mul])
  intro d hd
  have h₁ := in_divisor_range hw hd
  have h₂ := in_divisor_range hw (Nat.mem_divisors.mpr
    ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd),(Nat.mem_divisors.mp hd).2⟩)
  exact pair_total hl hr h₁ h₂ (fun _ hi => ha'.depleted zero_le_one (mem_Icc.mp h₁).1 _ hi)
    (fun _ hi => hb'.scaled (mem_Icc.mp h₂).1 hi)

end
end
end Collisions.Mass
