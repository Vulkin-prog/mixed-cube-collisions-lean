module

public import MixedCube.TestLow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Products of local progression constraints -/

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

/-- The empty set or a full residue class. -/
def Line (d : ℕ) (F : ℕ → ℂ) := ∀ n, F n ≠ 0 → F = rawTest d n

theorem Line.raw (d c : ℕ) : Line d (rawTest d c) := by
  intro n hn
  have he : (n:ZMod d) = c := by by_contra ht;exact hn (ite_eq_right ht)
  ext m
  simp only [rawTest,he]

theorem Line.point (hf : Line d F) (n : ℕ) : F n = 0 ∨ F n = 1 := by
  by_cases hn : F n = 0
  · exact Or.inl hn
  rw [hf n hn]
  exact Or.inr (ite_eq_left rfl)

theorem Line.real (hf : Line d F) (n : ℕ) : conj (F n) = F n := by
  rcases hf.point n with hn|hn <;> simp [hn]

theorem Line.inter (hf : Line d F) (hg : Line e G) : Line (d.lcm e) (F*G) := by
  intro n hn
  rw [Pi.mul_apply,mul_ne_zero_iff] at hn
  rw [hf n hn.1,hg n hn.2]
  ext m
  have he : (m:ZMod (d.lcm e)) = n ↔ (m:ZMod d) = n ∧ (m:ZMod e) = n := by
    have hh (t : ℕ) : (m:ZMod t) = n ↔ (t:ℤ) ∣ (m:ℤ)-n := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
        sub_eq_zero]
    rw [hh,hh,hh,Int.natCast_dvd,Int.natCast_dvd,Int.natCast_dvd,Nat.lcm_dvd_iff]
  simp only [Pi.mul_apply,rawTest,he]
  split_ifs <;> simp_all

theorem Line.times (hc : c.Coprime d) (u : ℕ) :
    Line d (fun m => rawTest d c (u*m)) := by
  intro n hn
  have he : ((u*n:ℕ):ZMod d) = c := by by_contra ht;exact hn (ite_eq_right ht)
  rw [Nat.cast_mul] at he
  have hu := isUnit_of_mul_isUnit_left (he.symm ▸ (ZMod.isUnit_iff_coprime c d).mpr hc :
    IsUnit ((u:ZMod d)*n))
  ext m
  simp only [rawTest,Nat.cast_mul,← he,hu.mul_right_inj]

theorem cut_expansion (hd : d ∈ q.divisors) (c u : ℕ) :
    (fun m => cut q d c (u*m)) =
      if u.Coprime q then
        ∑ e ∈ q.divisors, Bilinear.mu e •
          ((fun m => rawTest d c (u*m)) * rawTest e 0 : ℕ → ℂ) else 0 := by
  ext m
  have hn := (Nat.mem_divisors.mp hd).2
  have hi := Bilinear.mu_coprime (a := (q:ℤ)) (by exact_mod_cast hn) m
  simp only [Int.isCoprime_iff_gcd_eq_one,Int.gcd,Int.natAbs_natCast,← Nat.coprime_iff_gcd_eq_one,
    Bilinear.ds,Int.natCast_dvd] at hi
  by_cases hu : u.Coprime q
  · rw [ite_eq_left hu]
    simp only [cut,Nat.coprime_mul_iff_left,and_iff_right hu,Finset.sum_apply,Pi.smul_apply,Pi.mul_apply,
      smul_eq_mul]
    have he := congrArg (fun z : ℂ => z * rawTest d c (u*m)) hi
    simp only [sum_mul,ite_mul,zero_mul,one_mul] at he
    rw [he]
    refine sum_congr rfl fun e _ => ?_
    simp only [rawTest,Nat.cast_zero,ZMod.natCast_eq_zero_iff]
    split_ifs <;> simp
  simp [cut,Nat.coprime_mul_iff_left,hu]

end
end
end Collisions.Marked
