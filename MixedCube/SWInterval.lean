module

public import MixedCube.CentralConclusion
public import KloostermanComplements.RelativeBias
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Intervals on one factor of a product -/

namespace Collisions.Projection
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs box l2)
open FreeNumerator.Conduct (pool chiDelta twistI chare chare_nn)
open DirichletCharacter
open Bilinear Central
open FourierModel (sourceBand)

namespace Siegel

variable {q j k B₀ A₀ : ℕ} {a : ℤ} {χ : DC q}
    {X Y M N U V Q T B C A W R Z E β D ρ : ℝ} {F G u v : ℕ → ℂ}

/-! ## A small-conductor twist on one variable of a product interval

The proof for a segment adapts Brice Pouly's KloostermanComplements.LocalBias
(Apache-2.0) by keeping the segment throughout. -/

def sectionAt (U : ℝ) (d : ℕ) (A : ℕ × ℕ) :=
  (box U).filter fun i => i*d ∈ Ioc A.1 A.2

theorem segment_section (U : ℝ) (d : ℕ) (A : ℕ × ℕ) : Segment U (sectionAt U d A) := by
  refine ⟨filter_subset _ _, ?_⟩
  intro i hi j hj k hik hkj
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨(Segment.all U).between i hi j hj k hik hkj,
    mem_Ioc.mpr ⟨(mem_Ioc.mp hi').1.trans_le (Nat.mul_le_mul_right d hik),
      (Nat.mul_le_mul_right d hkj).trans (mem_Ioc.mp hj').2⟩⟩

theorem twist_piece (J : Finset ℕ) (hJ : Segment U J) [NeZero q] (hu : Bias U B₀ E u) (hp : 0 ≤ U) (he : 0 ≤ E)
    (hχ : 1 < (χ.conductor:ℝ)) (hd : (χ.conductor:ℝ) ≤ W) :
    ‖twistI u J χ‖ ≤ W*(U*tau q^B₀*E) := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hn := Sampling.Reduction.primitive_nonprincipal χ hχ
  have h₀ : twistI u J χ =
      ∑ i ∈ J with i.Coprime q, u i * χ.primitiveCharacter i := by
    rw [twistI,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    rw [Sampling.induced_value]
    split <;> simp
  have hg : 0 ≤ U*tau q^B₀*E := by unfold tau; positivity
  rw [h₀]
  conv_lhs => enter [1,2,i,2]; rw [nonprincipal_delta hn]
  simp only [mul_sum]
  rw [sum_comm]
  refine (norm_sum_le_of_le _ (fun z _ => show
    ‖∑ i ∈ J with i.Coprime q, u i * (χ.primitiveCharacter z * FreeNumerator.delta χ.conductor z.val i)‖ ≤
      U*tau q^B₀*E from ?_)).trans ?_
  · by_cases hz : IsUnit z
    · have hcop := (ZMod.isUnit_iff_coprime z.val χ.conductor).mp (by simpa using hz)
      simp_rw [mul_left_comm (u _) (χ.primitiveCharacter z),← mul_sum,norm_mul]
      exact (mul_le_mul (χ.primitiveCharacter.norm_le_one _) (hu _ hJ
        q (NeZero.pos _) _ (NeZero.pos _) _ hcop) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · simpa only [χ.primitiveCharacter.map_nonunit hz,zero_mul,mul_zero,
        sum_const_zero,norm_zero] using hg
  · rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hd hg

/-! ## Divisor weights on the two outer sums

Adapted from Brice Pouly's KloostermanComplements.OneBias and LogMoments
(Apache-2.0). No lower bound of order M^(1/5) is built into this box. -/

section

structure Setup (X Z C U V M N Q : ℝ) (k : ℕ) (u v G : ℕ → ℂ) : Prop where
  scale : LogBox X Z
  hc : 1 ≤ C
  cap : C ≤ Z
  m : 1 ≤ M
  n : 1 ≤ N
  q : 1 ≤ Q
  hm : 2*M ≤ X
  hn : N ≤ X
  hq : Q ≤ X
  left_one : 1 ≤ U
  right_one : 1 ≤ V
  fac : U*V = M
  left : Mild C k U u
  right : Mild C k V v
  last : Mild C k N G

variable (H₀ : Setup X Z C U V M N Q k u v G)
include H₀

theorem Setup.mpos : 0 < M := zero_lt_one.trans_le H₀.m
theorem Setup.npos : 0 < N := zero_lt_one.trans_le H₀.n
theorem Setup.qpos : 0 < Q := zero_lt_one.trans_le H₀.q
theorem Setup.zpos : 0 < Z := H₀.scale.logs.pos

theorem Setup.left_upper : U ≤ X := by
  have hm := H₀.mpos
  have h := le_mul_of_one_le_right (zero_le_one.trans H₀.left_one) H₀.right_one
  rw [H₀.fac] at h
  linarith [H₀.hm]

theorem Setup.right_upper : V ≤ X := by
  have hm := H₀.mpos
  have h := le_mul_of_one_le_left (zero_le_one.trans H₀.right_one) H₀.left_one
  rw [H₀.fac] at h
  linarith [H₀.hm]

omit H₀ in
theorem total_twist (hs : LogBox X Z) (hU : 0 ≤ U) (hu : U ≤ X) (hf : Mild C k U u)
    (hc : C ≤ Z) (χ : DC q) : ∑ i ∈ box U, ‖u i * χ i‖ ≤ U*Z^(toll k) := by
  refine hs.major hU hu (j := k) (by omega) fun i hi => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans
    ((hf i hi).trans (mul_le_mul_of_nonneg_right (hc.trans (by
      simpa using pow_le_pow_right₀ hs.logs.one (by decide : 1 ≤ 4))) (by unfold tau; positivity)))

end

/-! ## The local interval may be taken on any one of the three scales -/

def twisted (χ : DC q) (U V N : ℝ) (u v G : ℕ → ℂ) (A : ℕ × ℕ) :=
  ∑ i ∈ box U, ∑ j ∈ box V, ∑ n ∈ box N,
    (if n*(i*j) ∈ Ioc A.1 A.2 then (1:ℂ) else 0) *
      ((u i*χ i)*(v j*χ j)*(G n*χ n))

theorem rotate (χ : DC q) (U V N : ℝ) (u v G : ℕ → ℂ) (A : ℕ × ℕ) :
    twisted χ U V N u v G A = twisted χ V N U v G u A := by
  unfold twisted
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun n _ => sum_congr rfl fun i _ => ?_
  simp only [mul_left_comm,mul_comm]

theorem inner_eq (χ : DC q) (u v G : ℕ → ℂ) (A : ℕ × ℕ) (i j : ℕ) (N : ℝ) :
    (∑ n ∈ box N, (if n*(i*j) ∈ Ioc A.1 A.2 then (1:ℂ) else 0) *
      ((u i*χ i)*(v j*χ j)*(G n*χ n))) =
      (u i*χ i)*(v j*χ j)*twistI G (sectionAt N (i*j) A) χ := by
  simp only [twistI,sectionAt,sum_filter,mul_sum,ite_mul,one_mul,zero_mul,mul_ite,mul_zero]

theorem estimate [NeZero q] (hN : 0 ≤ N) (he : 0 ≤ E)
    (hc : χ ∈ pool (FreeNumerator.Conduct.window 1 W) q) (hb : Bias N B₀ E G)
    (hu : ∑ i ∈ box U, ‖u i*χ i‖ ≤ U*Z^(toll k))
    (hv : ∑ j ∈ box V, ‖v j*χ j‖ ≤ V*Z^(toll k)) (A : ℕ × ℕ) :
    ‖twisted χ U V N u v G A‖ ≤ W*(U*V)*N*(Z^(toll k))^2*E*tau q^B₀ := by
  obtain ⟨hl,hr⟩ := low_char hc
  have hw := zero_lt_one.trans (hl.trans_le hr)
  have ht : 0 ≤ tau q := Nat.cast_nonneg _
  refine le_trans (b := (∑ i ∈ box U, ‖u i*χ i‖)*(∑ j ∈ box V, ‖v j*χ j‖)*
      (W*(N*tau q^B₀*E))) ?_ ?_
  · rw [sum_mul,sum_mul]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [mul_sum,sum_mul]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [inner_eq,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (twist_piece _ (segment_section ..) hb hN he hl hr)
      (by positivity)
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul hu hv (by positivity)
      (le_trans (by positivity) hu)) (by positivity)).trans_eq (by ring)

end Siegel
end
end
end Collisions.Projection
