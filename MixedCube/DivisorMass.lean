module

public import MixedCube.LowMass
public import MixedCube.SquareTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Large common divisors on a dyadic interval -/

namespace Collisions.Marked
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto ray ch l2)
open FreeNumerator.Conduct (pool mem_pool zeta chiDelta lifted)
open DirichletCharacter
open Complements.Central (tau Point Cover same target target_coe target_unit inside in_box below_power)
open Collisions.Progressions (Ambient Between Near Inner Small)
variable {ι κ μ : Type*} {p q c d j k l r i w z f m n h g b u v t e L₀ D₀ q₁ q₂ r₁ r₂ n₁ n₂ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ ν ω σ x y ζ t₁ t₂ : ℝ} {a s s' : ℤ}
    {F G : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {E : Finset ι} {f₁ f₂ : ι → ℂ}


open Collisions.Progressions (rawTest Test test test_apply onSet onSet_apply span count_class)
open Collisions.Progressions (weighted weighted_apply)
open Complements.Central (divisor_totient tau_one)
variable {P P' : Test}
open FreeNumerator (mem_box card_box)

theorem box_gcd (hQ : 0 ≤ Q) (hq : 0 < q) (hI : I ⊆ box Q) :
    ∑ d ∈ I, (Nat.gcd q d:ℝ) ≤ tau q * (2*Q) := by
  have hh (i : ℕ) (_ : i ∈ I) : Nat.gcd q i ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hq.ne'⟩
  rw [← sum_fiberwise_of_maps_to hh]
  refine (sum_le_sum (g:=fun _ => 2*Q) ?_).trans_eq (by rw [sum_const,nsmul_eq_mul];rfl)
  intro g hg
  have hc : I.filter (fun i => Nat.gcd q i = g) ⊆ I.filter (g ∣ ·) := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,he ▸ Nat.gcd_dvd_right ..⟩
  have hm := FreeNumerator.multiples_bound (s:=I)
    (fun i hi => And.intro (in_box (hI hi)) ((mem_box hQ).mp (hI hi)).2)
    (by positivity) (Nat.pos_of_mem_divisors hg)
  rw [sum_congr rfl (g:=fun _ => (g:ℝ)) (fun _ hi => congrArg Nat.cast (mem_filter.mp hi).2),
    sum_const,nsmul_eq_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hc))
    (by positivity)).trans hm

def big (W : ℝ) (q : ℕ) (I : Finset ℕ) := I.filter fun d => W < (q.gcd d:ℝ)

theorem big_card (hQ : 0 ≤ Q) (hq : 0 < q) (hI : I ⊆ box Q) (hw : 0 < W) :
    ((big W q I).card:ℝ) ≤ tau q * (2*Q) / W := by
  rw [le_div_iff₀ hw]
  refine le_trans ?_ (box_gcd hQ hq (I:=big W q I) ((filter_subset _ I).trans hI))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun d hd => (mem_filter.mp hd).2.le

def sameLarge (q n : ℕ) (N W : ℝ) := (box N).filter
    (fun v => ∃ g ∈ q.divisors, W < (g:ℝ) ∧ (v:ZMod g) = n)

theorem same_card (hw : 0 < W) (hn : W ≤ N) (q n : ℕ) :
    ((sameLarge q n N W).card:ℝ) ≤ tau q * (2*N/W) := by
  let S (g : ℕ) := if W < (g:ℝ) then (box N).filter (fun v : ℕ => (v:ZMod g) = n) else ∅
  have hs : sameLarge q n N W ⊆ q.divisors.biUnion S := by
    intro v hv
    obtain ⟨hi,g,hg,hb,hr⟩ := mem_filter.mp hv
    exact mem_biUnion.mpr ⟨g,hg,by unfold S;rw [ite_eq_left hb];exact mem_filter.mpr ⟨hi,hr⟩⟩
  have hp := hw.le.trans hn
  refine le_trans (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)) ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (g:=fun _ => 2*N/W) ?_).trans_eq (by rw [sum_const,nsmul_eq_mul];rfl)
  intro g hg
  unfold S
  split
  next h =>
    refine (count_class (Nat.pos_of_mem_divisors hg) hp (box_span hp) _).trans ?_
    have he := div_le_div_of_nonneg_left hp hw h.le
    rw [mul_div_assoc]
    linarith [(le_div_iff₀ hw).mpr (show 1*W ≤ N by simpa)]
  simp only [card_empty,Nat.cast_zero]
  positivity

end
end
end Collisions.Marked
