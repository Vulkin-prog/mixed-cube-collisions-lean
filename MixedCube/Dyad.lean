module

public import MixedCube.Hits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Mass estimates in the square, uniform in the long variable -/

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

structure Dyad (a : ℤ) (I : Finset ℕ) (Q N W Z : ℝ) : Prop where
  qp : 0 < Q
  wp : 0 < W
  wn : W ≤ N
  one : 1 ≤ Z
  sub : I ⊆ box Q
  cp : ∀ q ∈ I, IsCoprime (q:ℤ) a
  tq : ∀ q ∈ I, tau q ≤ Z
  tn : ∀ n ∈ box N, tau n ≤ Z

namespace Dyad
variable (h : Dyad a I Q N W Z)
include h

theorem np : 0 < N := h.wp.trans_le h.wn
theorem zp : 0 < Z := zero_lt_one.trans_le h.one
theorem pos (hq : q ∈ I) : 0 < q := in_box (h.sub hq)
theorem ql (hq : q ∈ I) : Q < q := ((mem_box h.qp.le).mp (h.sub hq)).1
theorem card : (I.card:ℝ) ≤ 2*Q :=
  (Nat.cast_le.mpr (card_le_card h.sub)).trans (card_box h.qp.le)
theorem cp' (hq : q ∈ I) : (target a q).Coprime q := by
  have : NeZero q := ⟨(h.pos hq).ne'⟩
  exact target_unit (h.cp q hq)

theorem low_one (hq : q ∈ I) (m : ℕ) :
    ∑ v ∈ box N, proj a W m v q ≤ Z^3 * (2*N) / Q := by
  have : NeZero q := ⟨(h.pos hq).ne'⟩
  simp only [proj,mul_comm _ m]
  refine (low_mass (h.cp' hq) h.wn h.np.le m).trans ?_
  have hp := h.qp
  have hn := h.np
  have hz₀ := h.zp
  have hz : 0 ≤ tau q := Nat.cast_nonneg _
  gcongr
  · exact h.tq q hq
  · exact (h.ql hq).le

theorem low_all (m : ℕ) : ∑ q ∈ I, ∑ v ∈ box N, proj a W m v q ≤ 4 * Z^3 * N := by
  have hp := h.qp
  have hn := h.np
  have hz := h.zp
  refine (sum_le_sum (fun q hq => h.low_one hq m)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right h.card (by positivity)).trans_eq (by field_simp;ring)

theorem low_big (hq : q ∈ I) (m : ℕ) :
    ∑ d ∈ big W q I, ∑ v ∈ box N, proj a W m v d ≤ 4 * Z^4 * N / W := by
  have hp := h.qp
  have hn := h.np
  have hz := h.zp
  have hw := h.wp
  refine (sum_le_sum (fun d hd => h.low_one (filter_subset _ I hd) m)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc := (big_card hp.le (h.pos hq) h.sub hw).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (h.tq _ hq)
      (by positivity)) hw.le)
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by field_simp;ring)

theorem hit_all (hm : At a m N Z) :
    ∑ q ∈ I, ∑ v ∈ box N, ind a m v q ≤ 2 * Z * N := by
  rw [sum_comm]
  refine (sum_le_sum (fun v hv => hm.hits h.sub hv)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (card_box h.np.le) h.zp.le).trans_eq (by ring)
end Dyad

theorem Dyad.hit_big (h : Dyad a I Q N W Z) (hm : At a m N Z) (hq : q ∈ I)
    (hu : ind a m u q ≠ 0) :
    ∑ d ∈ big W q I, ∑ v ∈ box N, ind a m v d ≤ 2 * Z^2 * N / W := by
  let S := sameLarge q u N W
  have he : ∑ d ∈ big W q I, ∑ v ∈ box N, ind a m v d =
      ∑ v ∈ S, ∑ d ∈ big W q I, ind a m v d := by
    rw [sum_comm]
    symm
    refine sum_subset (filter_subset _ _) fun v hv hv' => sum_eq_zero fun d hd => ?_
    by_contra ht
    obtain ⟨hd,hg⟩ := mem_filter.mp hd
    exact hv' (mem_filter.mpr ⟨hv,_,Nat.mem_divisors.mpr
      ⟨Nat.gcd_dvd_left q d,(h.pos hq).ne'⟩,hg,ind_shared (h.pos hq) (h.pos hd)
        (h.cp q hq) hu ht⟩)
  rw [he]
  have hi : big W q I ⊆ box Q := (filter_subset _ I).trans h.sub
  refine (sum_le_sum (fun v hv => hm.hits hi (mem_filter.mp hv).1)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hw := h.wp
  have hn := h.np
  have hc := (same_card hw h.wn q u).trans
    (mul_le_mul_of_nonneg_right (h.tq _ hq) (by positivity))
  exact (mul_le_mul_of_nonneg_right hc h.zp.le).trans_eq (by ring)

end
end
end Collisions.Marked
