module

public import MixedCube.SWInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The small conductors with the product interval retained -/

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

/-! ## Small conductors with the cut retained before taking absolute values -/

theorem expansion (hw : 1 ≤ W) [NeZero q] (a : ℤ) (U V N : ℝ) (u v G : ℕ → ℂ) (A : ℕ × ℕ) :
    restricted q a 1 U V N u v G A - restricted q a W U V N u v G A =
      (q.totient:ℂ)⁻¹ * ∑ χ ∈ pool (FreeNumerator.Conduct.window 1 W) q,
        conj (χ (target a q)) * twisted χ N U V G u v A := by
  simp only [restricted,complementary hw,mul_add,sum_add_distrib,add_sub_cancel_left]
  simp only [twisted,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun χ _ => ?_
  rw [show j*(n*i) = i*j*n by ring, Nat.cast_mul,map_mul]
  ring

theorem Setup.twists (H₀ : Setup X Z C U V M N Q k u v G) [NeZero q]
    (he : 0 ≤ E) (h : OneBias U V N u v G B₀ E)
    (hc : χ ∈ pool (FreeNumerator.Conduct.window 1 W) q) (A : ℕ × ℕ) :
    ‖twisted χ N U V G u v A‖ ≤ W*M*N*(Z^(toll k))^2*E*tau q^B₀ := by
  have hu := zero_le_one.trans H₀.left_one
  have hv := zero_le_one.trans H₀.right_one
  have hn := H₀.npos.le
  have hu' := total_twist H₀.scale hu H₀.left_upper H₀.left H₀.cap χ
  have hv' := total_twist H₀.scale hv H₀.right_upper H₀.right H₀.cap χ
  have hn' := total_twist H₀.scale hn H₀.hn H₀.last H₀.cap χ
  rw [← H₀.fac]
  rcases h with h|h|h
  · rw [← rotate]
    exact (estimate hu he hc h hv' hn' A).trans_eq (by ring)
  · exact (estimate hv he hc h hn' hu' A).trans_eq (by ring)
  · rw [rotate]
    exact estimate hn he hc h hu' hv' A

/-! ## Small conductors with simultaneous choices of target and endpoints

The summation adapts Brice Pouly's KloostermanComplements.LowConductors
(Apache-2.0) to a majorant common to all targets and product intervals. -/

section

def smallFee (Z W M N Q E : ℝ) (k b q : ℕ) :=
  Z^2/Q * (W^2 * (W*M*N*(Z^(toll k))^2*E)) * tau q^b

variable (H₀ : Setup X Z C U V M N Q k u v G)
include H₀

theorem Setup.low_point (he : 0 ≤ E) (hw : 1 ≤ W) (h : OneBias U V N u v G B₀ E)
    (a : ℤ) (hq : q ∈ box Q) (A : ℕ × ℕ) :
    ‖restricted q a 1 U V N u v G A - restricted q a W U V N u v G A‖ ≤
      smallFee Z W M N Q E k B₀ q := by
  have : NeZero q := ⟨(in_box hq).ne'⟩
  have hm := H₀.mpos
  have hn := H₀.npos
  have hQ := H₀.qpos
  have hz := H₀.zpos
  have ht : 0 ≤ tau q := Nat.cast_nonneg _
  have hw' := zero_le_one.trans hw
  rw [expansion hw,norm_mul,norm_inv,Complex.norm_natCast,smallFee,
    mul_assoc (Z^2/Q),mul_assoc (W^2)]
  refine mul_le_mul (phi_price H₀.scale.logs hQ H₀.hq hq) ?_ (norm_nonneg _) (by positivity)
  refine (norm_sum_le_of_le _ (fun χ hχ => le_trans ?_ (H₀.twists he h hχ A))).trans ?_
  · rw [norm_mul,Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (low_count hw') (by positivity)

theorem Setup.low_total (he : 0 ≤ E) (hw : 0 ≤ W) (b : ℕ) :
    ∑ q ∈ box Q, smallFee Z W M N Q E k b q ≤ M*N*(Z^(leakage k b)*W^3*E) := by
  have hm := H₀.mpos
  have hn := H₀.npos
  have hQ := H₀.qpos
  have hz := H₀.zpos
  unfold smallFee
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (H₀.scale.tau_sum hQ.le H₀.hq b) (by positivity)).trans ?_
  refine le_trans (b := M*N*((Z^2 * (Z^(toll k))^2 * Z^(toll b))*W^3*E)) ?_ ?_
  · exact le_of_eq (by field_simp)
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (low_fee H₀.scale.logs.one k b)
        (by positivity)) he) (by positivity)

end

end Siegel
end
end
end Collisions.Projection
