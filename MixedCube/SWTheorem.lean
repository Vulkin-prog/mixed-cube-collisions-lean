module

public import MixedCube.SWProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The Siegel–Walfisz variant of Theorem 6.1 -/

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

/-! ## From the sum over signed targets to varying maxima for the ordinary discrepancy -/

open PrimeVariance.Sift (modulus)
open FreeNumerator.Cut (weight)

theorem bounded (ht : 1 ≤ T) (hs : support T U V N) (q : ℕ) (a : ℤ)
    (W : ℝ) (u v G : ℕ → ℂ) :
    BddAbove (Set.range fun I => ‖restricted q a W U V N u v G I‖) := by
  refine ⟨∑ s : ZMod (modulus T), 2*weight s *
    ‖single q a W U V N (factor T s u) (factor T s v) (factor T s G)‖, ?_⟩
  rintro _ ⟨I,rfl⟩
  dsimp only
  rw [separate hs]
  refine norm_sum_le_of_le _ fun s _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (interval_weight ht I s) (norm_nonneg _)

theorem maximum_nonneg (q : ℕ) (a : ℤ) (W U V N : ℝ) (u v G : ℕ → ℂ) :
    0 ≤ maximum q a W U V N u v G :=
  Real.iSup_nonneg fun _ => norm_nonneg _

/-- The discrepancy after restoring the coprime average. -/
def restored (q : ℕ) (a : ℤ) (U V N : ℝ) (u v G : ℕ → ℂ) (I : ℕ × ℕ) :=
  ∑ n ∈ box N, G n * ∑ i ∈ box U, ∑ j ∈ box V,
    (if i*j*n ∈ Ioc I.1 I.2 then (1:ℂ) else 0) *
      (u i * v j * FreeNumerator.delta q (target a q) (i*j*n))

/-- The residue and both endpoints can depend on the modulus. -/
def joint (q : ℕ) (S : Finset ℤ) (U V N : ℝ) (u v G : ℕ → ℂ) :=
  ⨆ x : ℤ × ℕ × ℕ, if x.1 ∈ S ∧ IsCoprime (q:ℤ) x.1 then
    ‖restored q x.1 U V N u v G x.2‖ else 0

theorem principal (hq : 0 < q) (ha : IsCoprime (q:ℤ) a) (U V N : ℝ)
    (u v G : ℕ → ℂ) (A : ℕ × ℕ) :
    restored q a U V N u v G A = restricted q a 1 U V N u v G A := by
  have : NeZero q := ⟨hq.ne'⟩
  simp only [restored,restricted,FreeNumerator.Weights.principal hq (target_unit ha)]

theorem joint_point (ht : 1 ≤ T) (hs : support T U V N) (hq : 0 < q) (S : Finset ℤ)
    (h : ∀ (a : ℤ) (A : ℕ × ℕ), ‖restricted q a 1 U V N u v G A -
      restricted q a D U V N u v G A‖ ≤ R) :
    ∀ x : ℤ × ℕ × ℕ, (if x.1 ∈ S ∧ IsCoprime (q:ℤ) x.1 then
      ‖restored q x.1 U V N u v G x.2‖ else 0) ≤
      (∑ a ∈ S with IsCoprime (q:ℤ) a, maximum q a D U V N u v G) + R := by
  rintro ⟨a,I⟩
  have H := fun a => maximum_nonneg q a D U V N u v G
  dsimp only
  split
  · next ha =>
      rw [principal hq ha.2]
      refine (norm_le_norm_sub_add (restricted q a 1 U V N u v G I)
        (restricted q a D U V N u v G I)).trans ?_
      rw [add_comm]
      exact add_le_add ((le_ciSup (bounded ht hs q a D u v G) I).trans
        (single_le_sum (f := fun a => maximum q a D U V N u v G)
          (fun a _ => H a) (mem_filter.mpr ha))) (h a I)
  · exact add_nonneg (sum_nonneg fun a _ => H a) ((norm_nonneg _).trans (h a I))

theorem UniformError.transfer (ht : 1 ≤ T) (hs : support T U V N) (S : Finset ℤ)
    (h : UniformError Q U V N 1 D u v G R) :
    ∑ q ∈ box Q, joint q S U V N u v G ≤
      (∑ q ∈ box Q, ∑ a ∈ S with IsCoprime (q:ℤ) a, maximum q a D U V N u v G) + R := by
  obtain ⟨r,hr,hR⟩ := h
  refine le_trans ?_ (add_le_add (le_refl _) hR)
  rw [← sum_add_distrib]
  exact sum_le_sum fun q hq => ciSup_le (joint_point ht hs (in_box hq) S (hr q hq))

/-! ## Removal of the projection with both choices depending on the modulus -/

theorem small_range (h : Frame ρ Y Z M N Q)
    (he : U*V = M) (hU : M^(2/15:ℝ) ≤ U) (hV : M^(2/15:ℝ) ≤ V) :
    Range Y U V M N Q := by
  have hh : Y^(1/10:ℝ) ≤ M^(2/15:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le h.one
      (by norm_num : (1/10:ℝ) ≤ (1-1/7000)*(2/15))).trans
        (below_power h.mmin (by norm_num) h.pos)
  exact ⟨he,hh.trans hU,hh.trans hV,(Real.rpow_le_rpow_of_exponent_le h.one
    (by norm_num : (1/10:ℝ) ≤ 1-1/7000)).trans h.nlo,h.eight,h.qone,
    by linarith [h.qp,h.q4]⟩

theorem absorb (hy : 0 < Y) (hl : 1+B ≤ log Y) (hB : 1 ≤ B)
    (hv : M*N ≤ B*Y^2) (he : Y^(-β) ≤ (log Y)^(-(A+1))) :
    Y^(2-β) + M*N/(log Y)^(A+1) ≤ Y^2/(log Y)^A := by
  have hp : 0 < log Y := by linarith
  rw [Real.rpow_neg hp.le] at he
  rw [sub_eq_add_neg,Real.rpow_add hy,Real.rpow_two,div_eq_mul_inv]
  refine (add_le_add (mul_le_mul_of_nonneg_left he (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hv (by positivity))).trans ?_
  rw [← add_mul,← one_add_mul,← div_eq_mul_inv,Real.rpow_add hp,Real.rpow_one]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hl (sq_nonneg _))
    (by positivity)).trans_eq ?_
  field_simp

/-- The paragraph following Theorem 6.1, with a product interval that can
depend on the modulus. The order j is chosen before both implicit constants. -/
theorem siegel_walfisz (hp : 0 < ρ) (hr : ρ < 1/2) (A : ℝ) (k b : ℕ) :
    ∃ j : ℕ, 0 < j ∧ ∀ B C : ℝ, 1 ≤ B → 1 ≤ C →
      ∀ᶠ Y : ℝ in atTop, ∀ {U V M N Q : ℝ} {S : Finset ℤ} {u v G : ℕ → ℂ},
        Sizes ρ Y B M N Q → U*V = M → M^(2/15:ℝ) ≤ U → M^(2/15:ℝ) ≤ V →
        Mild B k U u → Mild B k V v → Mild B k N G →
        (S.card:ℝ) ≤ Y^(beta ρ/2) → (∀ a ∈ S, Target B M N a) →
        OnOne U V N u v G b j C →
        ∑ q ∈ box Q, joint q S U V N u v G ≤ Y^2/(log Y)^A := by
  obtain ⟨j,hj,h⟩ := projection_cost (A+1) k b
  refine ⟨j,hj,?_⟩
  intro B C hB hC
  filter_upwards [h B C hB hC,theorem_6_1 hp hr B k,ready hp hr,
    (tendsto_rpow_atTop (loss_pos hr)).eventually (eventually_ge_atTop B),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1+B)),
    Sampling.Reduction.negative_power (A+1) (half_pos (beta_pos hr))]
    with Y h₀ h₁ h₂ h₃ h₄ h₅
  intro U V M N Q S u v G hs he hU hV hu hv hg hs' ha hb
  have H : Frame ρ Y (Y^loss ρ) M N Q := ⟨h₂,widen h₂.pos hs h₃⟩
  have hc := h₀ (small_range H he hU hV) hu hv hg hb
  have hm := h₁ hs he hU hV hu hv hg hs' ha
  exact (hc.transfer (by linarith [H.four] : 1 ≤ Y^4) (H.supported hU hV he) S).trans
    ((add_le_add hm (le_refl _)).trans (absorb H.pos h₄ hB hs.hi h₅))

/-! ## The original form of the Siegel–Walfisz variant after Theorem 6.1 -/

def uncut (q : ℕ) (a : ℤ) (U V N : ℝ) (u v G : ℕ → ℂ) :=
  ∑ n ∈ box N, G n * ∑ i ∈ box U, ∑ j ∈ box V,
    u i * v j * FreeNumerator.delta q (target a q) (i*j*n)

theorem full (hs : support T U V N) (q : ℕ) (a : ℤ) (u v G : ℕ → ℂ) :
    restored q a U V N u v G (0,⌊T⌋₊) = uncut q a U V N u v G := by
  refine sum_congr rfl fun n hn => congrArg (G n * ·) (sum_congr rfl fun i hi =>
    sum_congr rfl fun j hj => ?_)
  have hp := Nat.mul_pos (Nat.mul_pos (in_box hi) (in_box hj)) (in_box hn)
  have he : i*j*n ∈ Ioc 0 ⌊T⌋₊ := mem_Ioc.mpr ⟨hp,Nat.le_floor (hs i hi j hj n hn)⟩
  simp only [ite_eq_left he,one_mul]

theorem dominates (ht : 1 ≤ T) (hs : support T U V N) (hq : 0 < q) (S : Finset ℤ)
    (u v G : ℕ → ℂ) (a : ℤ) (I : ℕ × ℕ) :
    (if a ∈ S ∧ IsCoprime (q:ℤ) a then ‖restored q a U V N u v G I‖ else 0) ≤
      joint q S U V N u v G := by
  have hh := joint_point (D := 1) (u := u) (v := v) (G := G) (R := 0)
    ht hs hq S (fun _ _ => by simp)
  unfold joint
  refine le_ciSup (f := fun x : ℤ × ℕ × ℕ =>
    if x.1 ∈ S ∧ IsCoprime (q:ℤ) x.1 then ‖restored q x.1 U V N u v G x.2‖ else 0)
    ⟨(∑ c ∈ S with IsCoprime (q:ℤ) c, maximum q c 1 U V N u v G)+0,?_⟩ (a,I)
  rintro _ ⟨x,rfl⟩
  exact hh x

/-- Specialization to the unnumbered statement in §6, with no product cutoff. -/
theorem without_interval (hp : 0 < ρ) (hr : ρ < 1/2) (A : ℝ) (k b : ℕ) :
    ∃ j : ℕ, 0 < j ∧ ∀ B C : ℝ, 1 ≤ B → 1 ≤ C →
      ∀ᶠ Y : ℝ in atTop, ∀ {U V M N Q : ℝ} {S : Finset ℤ} {u v G : ℕ → ℂ},
        Sizes ρ Y B M N Q → U*V = M → M^(2/15:ℝ) ≤ U → M^(2/15:ℝ) ≤ V →
        Mild B k U u → Mild B k V v → Mild B k N G →
        (S.card:ℝ) ≤ Y^(beta ρ/2) → (∀ a ∈ S, Target B M N a) →
        OnOne U V N u v G b j C →
        ∑ q ∈ box Q, (⨆ a : ℤ, if a ∈ S ∧ IsCoprime (q:ℤ) a then
          ‖uncut q a U V N u v G‖ else 0) ≤ Y^2/(log Y)^A := by
  obtain ⟨j,hj,h⟩ := siegel_walfisz hp hr A k b
  refine ⟨j,hj,?_⟩
  intro B C hB hC
  filter_upwards [h B C hB hC,ready hp hr,
    (tendsto_rpow_atTop (loss_pos hr)).eventually (eventually_ge_atTop B)] with Y h₀ h₁ h₂
  intro U V M N Q S u v G hs he hU hV hu hv hg hs' ha hb
  have H : Frame ρ Y (Y^loss ρ) M N Q := ⟨h₁,widen h₁.pos hs h₂⟩
  have hT := H.supported hU hV he
  refine le_trans (sum_le_sum fun q hq => ?_) (h₀ hs he hU hV hu hv hg hs' ha hb)
  refine ciSup_le fun a => ?_
  rw [← full hT]
  exact dominates (by linarith [H.four]) hT (in_box hq) S u v G a _

end Siegel
end
end
end Collisions.Projection
