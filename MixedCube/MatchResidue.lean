module

public import MixedCube.BareControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Compatibility at the intersection of two congruences -/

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
variable {ι κ μ : Type*} {p q c d j k l r i w z f m n g b u v t e L₀ D₀ q₁ q₂ r₁ r₂ n₁ n₂ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ ν ω σ x y ζ t₁ t₂ : ℝ} {a s s' : ℤ}
    {F G : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {E : Finset ι} {f₁ f₂ : ι → ℂ}


open Collisions.Progressions (rawTest Test test test_apply onSet onSet_apply span count_class)
open Collisions.Progressions (weighted weighted_apply)
open Complements.Central (divisor_totient tau_one)
variable {P P' : Test}
open FreeNumerator (mem_box card_box)
variable {s₀ t₀ : ℕ × ℕ} {w₀ w₁ : Quad} {S₀ T₀ : Finset Quad}
    {E₀ : Finset (ℕ × ℕ)} {b₀ : ι → ℕ} {c₀ : Quad → ℂ}
open Progressions (Thin large_squares)
open Progressions (pair pair_apply common)
variable {Λ : ℕ → ℂ}
open FreeNumerator (e_add e_sub e_neg e_std e_eq_of_mod e_zero norm_e phase_add phase_sub phase_neg
  phase_norm phase_nat_mul)
variable {s₁ s₂ : ℤ} {T₁ T₂ : Finset ℤ} {n₀ j₀ j₁ k₀ l₀ a₀ t₀' : ℕ}

def ok (a : ℤ) (q u m : ℕ) := (q:ℤ) ∣ (u:ℤ)*m-a

theorem ok_iff (hq : 0 < q) :
    ok a q u m ↔ rawTest q (target a q) (u*m) ≠ 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [ok,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    Int.cast_natCast,sub_eq_zero,← target_coe a,← Nat.cast_mul,rawTest]
  split <;> simp_all

theorem ok.unit (he : ok a q u m) (ha : IsCoprime (q:ℤ) a) : u.Coprime q := by
  rw [ok,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    Int.cast_natCast,sub_eq_zero] at he
  have hc := (ZMod.isUnit_intCast_iff_isCoprime ..).mpr ha
  rw [← he] at hc
  exact (ZMod.isUnit_iff_coprime u q).mp (isUnit_of_mul_isUnit_left hc)

theorem ok.down (he : ok a q u m) (hd : d ∣ q) : ok a d u m :=
  dvd_trans (by exact_mod_cast hd) he

theorem ok.shared (hu : ok a q u m) (hv : ok a d v m) (hq : 0 < q) (hd : 0 < d)
    (ha : IsCoprime (q:ℤ) a) :
    (u:ZMod (q.gcd d)) = v := by
  exact (ind_shared hq hd ha (norm_ne_zero_iff.mpr ((ok_iff hq).mp hu))
    (norm_ne_zero_iff.mpr ((ok_iff hd).mp hv))).symm

theorem ok.find (hq : 0 < q) (hu : u.Coprime q) (a : ℤ) : ∃ m, ok a q u m := by
  have : NeZero q := ⟨hq.ne'⟩
  refine ⟨((u:ZMod q)⁻¹*a).val,?_⟩
  rw [ok,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    Int.cast_natCast,sub_eq_zero,ZMod.natCast_zmod_val,← mul_assoc,
    ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime ..).mpr hu),one_mul]

theorem ok.move (he : ok a q u m) (hn : n ≡ m [MOD q]) : ok a q u n := by
  unfold ok at he ⊢
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    (ZMod.natCast_eq_natCast_iff ..).mpr hn] at he ⊢
  exact he

theorem ok.both (hq : 0 < q) (hd : 0 < d) (hu : u.Coprime q) (hv : v.Coprime d)
    (he : (u:ZMod (q.gcd d)) = v) (a : ℤ) :
    detect a ((q,d),u,v) ≠ 0 := by
  obtain ⟨j,hj⟩ := ok.find hq hu a
  obtain ⟨k,hk⟩ := ok.find hd hv a
  have hl := hj.down (Nat.gcd_dvd_left q d)
  have hr := hk.down (Nat.gcd_dvd_right q d)
  simp only [ok,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,
    Int.cast_natCast,sub_eq_zero,he] at hl hr
  have hjk : j ≡ k [MOD q.gcd d] := (ZMod.natCast_eq_natCast_iff ..).mp
    (((ZMod.isUnit_iff_coprime v _).mpr (hv.of_dvd_right (Nat.gcd_dvd_right ..))).mul_right_inj.mp
      (hl.trans hr.symm))
  obtain ⟨m,hm,hm'⟩ := Nat.chineseRemainder' hjk
  intro h
  exact (mul_ne_zero ((ok_iff hq).mp (hj.move hm)) ((ok_iff hd).mp (hk.move hm')))
    (congrFun h m)

end
end
end Collisions.Marked
