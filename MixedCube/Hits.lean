module

public import MixedCube.DivisorMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Counting moduli for a fixed pair of factors -/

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

def ind (a : ℤ) (m u q : ℕ) := ‖rawTest q (target a q) (u*m)‖

def proj (a : ℤ) (W : ℝ) (m u q : ℕ) := ‖low W q (target a q) (u*m)‖

theorem ind_nonneg : 0 ≤ ind a m u q := norm_nonneg _

theorem ind_le : ind a m u q ≤ 1 := by unfold ind rawTest;split <;> simp

theorem proj_nonneg : 0 ≤ proj a W m u q := norm_nonneg _

theorem ind_dvd (hq : 0 < q) (hu : ind a m u q ≠ 0) :
    (q:ℤ) ∣ (u:ℤ)*m-a := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    Int.cast_natCast,sub_eq_zero,← target_coe a,← Nat.cast_mul]
  by_contra he
  exact hu (by rw [ind,rawTest,ite_eq_right he,norm_zero])

theorem ind_shared (hq : 0 < q) (hd : 0 < d) (ha : IsCoprime (q:ℤ) a)
    (hu : ind a m u q ≠ 0) (hv : ind a m v d ≠ 0) :
    (v:ZMod (q.gcd d)) = u := by
  have ht (w p : ℕ) (hp : 0 < p) (h : ind a m w p ≠ 0) (hg : q.gcd d ∣ p) :
      (w:ZMod (q.gcd d))*m = a := by
    have he := dvd_trans (show (↑(q.gcd d):ℤ) ∣ p by exact_mod_cast hg) (ind_dvd hp h)
    simpa only [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
      sub_eq_zero] using he
  have he := ht u q hq hu (Nat.gcd_dvd_left q d)
  have hc : IsUnit (a:ZMod (q.gcd d)) :=
    (ZMod.isUnit_intCast_iff_isCoprime ..).mpr
      (ha.of_isCoprime_of_dvd_left (by exact_mod_cast Nat.gcd_dvd_left q d))
  rw [← he] at hc
  exact (isUnit_of_mul_isUnit_right hc).mul_left_inj.mp ((ht v d hd hv
    (Nat.gcd_dvd_right q d)).trans he.symm)

structure At (a : ℤ) (m : ℕ) (N Z : ℝ) : Prop where
  ne : ∀ u ∈ box N, (u:ℤ)*m-a ≠ 0
  cost : ∀ u ∈ box N, tau ((u:ℤ)*m-a).natAbs ≤ Z

theorem At.hits (h : At a m N Z) (hI : I ⊆ box Q) (hu : u ∈ box N) :
    ∑ q ∈ I, ind a m u q ≤ Z := by
  let J := I.filter fun q => ind a m u q ≠ 0
  have hs : J ⊆ ((u:ℤ)*m-a).natAbs.divisors := by
    intro q hq
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hq
    exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (ind_dvd (in_box (hI h₁)) h₂),
      Int.natAbs_ne_zero.mpr (h.ne _ hu)⟩
  have he : ∑ q ∈ I, ind a m u q = ∑ q ∈ J, ind a m u q :=
    (sum_subset (filter_subset _ I) fun q hi hj =>
      by_contra fun hn => hj (mem_filter.mpr ⟨hi,hn⟩)).symm
  rw [he]
  refine (sum_le_sum (g:=fun _ => 1) (fun _ _ => ind_le)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact (Nat.cast_le.mpr (card_le_card hs)).trans (h.cost _ hu)

end
end
end Collisions.Marked
