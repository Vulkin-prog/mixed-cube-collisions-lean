module

public import MixedCube.SWLow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Intermediate conductors and Fourier separation -/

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

/-! ## A majorant on an intermediate range of conductors independent of the target

Adapted from Brice Pouly's KloostermanComplements.BandSquare and RestoreAverage
(Apache-2.0), taking absolute values before choosing the residue. -/

def middleFee (Z Q : ℝ) (s I J : Finset ℕ) (F G : ℕ → ℂ) (q : ℕ) :=
  Z^2/Q * ∑ χ ∈ pool s q, ‖twistI F J χ‖ * ‖twistI G I χ‖

theorem middle_nonneg (Z : ℝ) (hq : 0 < Q) (s I J : Finset ℕ) (F G : ℕ → ℂ) (q : ℕ) :
    0 ≤ middleFee Z Q s I J F G q := by unfold middleFee; positivity

theorem middle_square (Z Q : ℝ) (s I J : Finset ℕ) (F G : ℕ → ℂ) :
    (∑ q ∈ box Q, middleFee Z Q s I J F G q)^2 ≤ (Z^2/Q)^2 *
      ((∑ q ∈ box Q, chare s F J q) * ∑ q ∈ box Q, chare s G I q) := by
  unfold middleFee
  rw [← mul_sum,mul_pow]
  exact mul_le_mul_of_nonneg_left (sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun _ _ => chare_nn ..) (fun _ _ => chare_nn ..)
      (fun q _ => sum_mul_sq_le_sq_mul_sq (pool s q) _ _)) (sq_nonneg _)

theorem middle_sum (hx : Logs X Z) (hQ : 0 < Q) (hX : Q ≤ X)
    (hm : 1 ≤ M) (hn : 1 ≤ N) (hw : 0 < W) (hd : 1 ≤ D) (hD : D ≤ 2*X)
    (hy : D*W ≤ M) (hz : D*W ≤ N) (ha : 0 ≤ A)
    (hF : l2 (box M) F ^ 2 ≤ M*A) (hG : l2 (box N) G ^ 2 ≤ N*A) :
    ∑ q ∈ box Q, middleFee Z Q (FreeNumerator.Conduct.window W D) (box N) (box M) F G q ≤
      2*Z^7*A*M*N / W := by
  have := hx.pos
  refine le_of_sq_le_sq ((middle_square Z Q ..).trans ?_) (by positivity)
  have he := mul_le_mul (band_mass hx hQ hX hm hw hd hD hy hF)
    (band_mass hx hQ hX hn hw hd hD hz hG) (sum_nonneg fun _ _ => chare_nn ..)
      (by positivity)
  exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq (by field_simp)



theorem middle_both (Z : ℝ) (hq : 0 < Q) (M : ℝ) (s I : Finset ℕ) (F G : ℕ → ℂ) (q : ℕ) :
    middleFee Z Q s I (sourceBand M) F G q ≤
      middleFee Z Q s I (box M) F G q + middleFee Z Q s I (box (2*M)) F G q := by
  simp only [middleFee,twistI,bands_eq,sum_union (bands_disjoint _)]
  rw [← mul_add,← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun χ _ => ?_) (by positivity)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le ..) (norm_nonneg _)

/-! ## The intermediate band for the convolution of two short factors

Adapted from Brice Pouly's KloostermanComplements.RestoreAverage
and NaturalProduct (Apache-2.0) with a pointwise bound before summing. -/

section

variable (H₀ : Setup X Z C U V M N Q k u v G)
include H₀

theorem Setup.medium (hw : 0 < W) (hd : 1 ≤ D) (hD : D ≤ 2*X)
    (hy : D*W ≤ M) (hz : D*W ≤ N) (B : ℕ) :
    ∑ q ∈ box Q, middleFee Z Q (FreeNumerator.Conduct.window W D) (box N) (sourceBand M)
      (productSeq U V u v) G q ≤ M*N*(Z^(leakage k B)/W) := by
  have hm := H₀.mpos
  have hn := H₀.npos
  have hZ := H₀.zpos
  have hc := H₀.scale.single hn.le H₀.hn H₀.last H₀.hc H₀.cap
  have hh (T : ℝ) (h₁ : M ≤ T) (h₂ : T ≤ X) :=
    middle_sum H₀.scale.logs H₀.qpos H₀.hq (H₀.m.trans h₁) H₀.n hw hd hD (hy.trans h₁) hz
      (by positivity : 0 ≤ Z^(toll k))
      (H₀.scale.product (hm.le.trans h₁) h₂ H₀.left H₀.right H₀.hc H₀.cap) hc
  have h₂ : M ≤ 2*M := by linarith
  refine (sum_le_sum (fun q _ => middle_both Z H₀.qpos M _ _ _ _ q)).trans ?_
  rw [sum_add_distrib]
  refine ((add_le_add (hh M le_rfl (h₂.trans H₀.hm))
    (hh (2*M) h₂ H₀.hm)).trans ?_)
  refine le_trans (b := M*N*((6*Z^7*Z^(toll k))/W)) (le_of_eq (by ring)) ?_
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (medium_fee H₀.scale.logs.big k B) hw.le) (by positivity)


theorem Setup.unfold_single (q : ℕ) (a : ℤ) (W : ℝ) :
    single q a W U V N u v G = Central.entry a W (box N) (sourceBand M) (productSeq U V u v) G q := by
  simp only [← H₀.fac,single,Central.entry]
  refine sum_congr rfl fun n _ => ?_
  exact congrArg (G n * ·) (product_apply (zero_lt_one.trans_le H₀.left_one)
    (zero_lt_one.trans_le H₀.right_one) u v (fun z => chiDelta W q (target a q) (z*n))).symm

theorem Setup.point (hw : W ≤ D) (hq : q ∈ box Q) (a : ℤ) :
    ‖single q a W U V N u v G - single q a D U V N u v G‖ ≤
      middleFee Z Q (FreeNumerator.Conduct.window W D) (box N) (sourceBand M)
        (productSeq U V u v) G q := by
  have : NeZero q := ⟨(in_box hq).ne'⟩
  rw [H₀.unfold_single,H₀.unfold_single,band_change a hw,add_sub_cancel_left]
  exact band_point H₀.scale.logs H₀.qpos H₀.hq hq ..

end

/-! ## Fourier separation only on the intermediate range

A single endpoint-free majorant controls every residue, with a logarithmic
cost independent of the length of the list. -/

section

open PrimeVariance.Sift (modulus)
open FreeNumerator.Cut (weight weight_pos)

def cutFee (X Z W D M N Q U V : ℝ) (u v G : ℕ → ℂ) (q : ℕ) :=
  ∑ s : ZMod (modulus X), 2*weight s *
    middleFee Z Q (FreeNumerator.Conduct.window W D) (box N) (sourceBand M)
      (productSeq U V (factor X s u) (factor X s v)) (factor X s G) q

theorem mild_factor (hu : Mild C k U u) (X : ℝ) (s : ZMod (modulus X)) :
    Mild C k U (factor X s u) := fun i hi => (factor_norm ..).trans_le (hu i hi)

variable (H₀ : Setup X Z C U V M N Q k u v G)
include H₀

theorem Setup.shift (s : ZMod (modulus X)) :
    Setup X Z C U V M N Q k (factor X s u) (factor X s v) (factor X s G) :=
  { H₀ with left := mild_factor H₀.left X s
            right := mild_factor H₀.right X s
            last := mild_factor H₀.last X s }

theorem Setup.cut_point (hX : 4 ≤ X) (hs : support X U V N) (hw : W ≤ D)
    (hq : q ∈ box Q) (a : ℤ) (A : ℕ × ℕ) :
    ‖restricted q a W U V N u v G A - restricted q a D U V N u v G A‖ ≤
      cutFee X Z W D M N Q U V u v G q := by
  rw [separate hs,separate hs,← sum_sub_distrib]
  refine norm_sum_le_of_le _ fun s _ => ?_
  rw [← mul_sub,norm_mul]
  exact mul_le_mul (interval_weight (by linarith) A s) ((H₀.shift s).point hw hq a)
    (norm_nonneg _) (mul_nonneg (by norm_num) (weight_pos _).le)

theorem Setup.cut_total (hX : 4 ≤ X) (hw : 0 < W) (hd : 1 ≤ D) (hD : D ≤ 2*X)
    (hy : D*W ≤ M) (hz : D*W ≤ N) (b : ℕ) :
    ∑ q ∈ box Q, cutFee X Z W D M N Q U V u v G q ≤ Z^2*(M*N*(Z^(leakage k b)/W)) := by
  have hm := H₀.mpos
  have hn := H₀.npos
  have hZ := H₀.zpos
  unfold cutFee
  rw [sum_comm]
  refine le_trans (b := ∑ s : ZMod (modulus X), 2*weight s *
    (M*N*(Z^(leakage k b)/W))) (sum_le_sum fun s _ => ?_) ?_
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left ((H₀.shift s).medium hw hd hD hy hz b)
      (mul_nonneg (by norm_num) (weight_pos _).le)
  · rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (cut_cost hX H₀.scale.logs) (by positivity)

end

end Siegel
end
end
end Collisions.Projection
