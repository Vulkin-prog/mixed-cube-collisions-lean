module

public import MixedCube.SWMedium
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Uniform removal of the nonprincipal characters -/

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

/-! ## Two extra logarithmic powers of the splitting scale pay for separation -/

/-- A single nonnegative error per modulus works for all signed representatives
and all individual intervals. -/
def UniformError (Q U V N W D : ℝ) (u v G : ℕ → ℂ) (R : ℝ) : Prop :=
  ∃ r : ℕ → ℝ, (∀ q ∈ box Q, ∀ (a : ℤ) (A : ℕ × ℕ),
    ‖restricted q a W U V N u v G A - restricted q a D U V N u v G A‖ ≤ r q) ∧
    ∑ q ∈ box Q, r q ≤ R

theorem Setup.join (H₀ : Setup X Z C U V M N Q k u v G)
    (hX : 4 ≤ X) (hs : support X U V N) (he : 0 ≤ E)
    (hw : 1 ≤ W) (hwd : W ≤ D) (hD : D ≤ 2*X) (hy : D*W ≤ M) (hz : D*W ≤ N)
    (hb : OneBias U V N u v G B₀ E) :
    UniformError Q U V N 1 D u v G
      (M*N*(Z^(leakage k B₀)*W^3*E) + Z^2*(M*N*(Z^(leakage k B₀)/W))) := by
  refine ⟨fun q => smallFee Z W M N Q E k B₀ q + cutFee X Z W D M N Q U V u v G q,?_,?_⟩
  · intro q hq a A
    exact (norm_sub_le_norm_sub_add_norm_sub _ (restricted q a W U V N u v G A) _).trans
      (add_le_add (H₀.low_point he hw hb a hq A) (H₀.cut_point hX hs hwd hq a A))
  · rw [sum_add_distrib]
    exact add_le_add (H₀.low_total he (zero_le_one.trans hw) B₀)
      (H₀.cut_total hX (zero_lt_one.trans_le hw) (hw.trans hwd) hD hy hz B₀)

theorem UniformError.mono (h : UniformError Q U V N W D u v G A)
    (hA : A ≤ B) : UniformError Q U V N W D u v G B := by
  obtain ⟨r,hr,h⟩ := h
  exact ⟨r,hr,h.trans hA⟩

theorem split_total (hl : 2^20 ≤ log Y) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (k b : ℕ) (hA : A ≤ (j:ℝ)) :
    let Z := logScale Y
    let W := splitAt Y k b (j+2)
    M*N*(Z^(leakage k b)*W^3*errorRate Y k b (j+2)) +
      Z^2*(M*N*(Z^(leakage k b)/W)) ≤ M*N/(log Y)^A := by
  dsimp only
  rw [split_cost hl,split_low hl]
  have hz : 1 ≤ logScale Y := le_trans (by norm_num) (log_scale_ge hl)
  have hp := zero_lt_one.trans_le hz
  let t := 1/(logScale Y)^(j+1)
  have ht : 0 ≤ t := by unfold t; positivity
  have he : (logScale Y)^2 * (1/(logScale Y)^(j+2+1)) = t := by
    rw [show j+2+1 = (j+1)+2 by omega,pow_add]
    unfold t
    field_simp
  have ha : 1/(logScale Y)^(j+2+1) ≤ t :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hz (by omega))
  rw [mul_left_comm ((logScale Y)^2),he,← mul_add,div_eq_mul_one_div (M*N)]
  exact mul_le_mul_of_nonneg_left ((add_le_add_left ha _).trans
    ((le_add_of_nonneg_right ht).trans (combined_cost hl hA))) (by positivity)

/-! ## Scales for restoring the principal average, without the narrow bilinear window -/

section

structure Range (Y U V M N Q : ℝ) : Prop where
  fac : U*V = M
  first : Y^(1/10:ℝ) ≤ U
  second : Y^(1/10:ℝ) ≤ V
  third : Y^(1/10:ℝ) ≤ N
  size : 8*(M*N) ≤ Y^4
  bottom : 1 ≤ Q
  top : Q ≤ Y^4

variable (h : Range Y U V M N Q)
include h

theorem Range.bounds (hy : 1 ≤ Y) : 1 ≤ U ∧ 1 ≤ V ∧ 1 ≤ N ∧ Y^(1/10:ℝ) ≤ M := by
  have he := Real.one_le_rpow hy (by norm_num : (0:ℝ) ≤ 1/10)
  refine ⟨he.trans h.first,he.trans h.second,he.trans h.third,?_⟩
  exact h.first.trans ((le_mul_of_one_le_right (zero_le_one.trans (he.trans h.first))
    (he.trans h.second)).trans h.fac.le)

theorem Range.prepare (hy : 2 ≤ Y) (hl : 2^20 ≤ log Y)
    (hc : 1 ≤ C) (hC : C ≤ log Y)
    (hu : Mild C k U u) (hv : Mild C k V v) (hg : Mild C k N G) :
    Setup (Y^4) (logScale Y) C U V M N Q k u v G := by
  have he : 1 ≤ log Y := le_trans (by norm_num) hl
  have hz : C ≤ logScale Y := hC.trans (le_self_pow₀ he (by decide : (2:ℕ) ≠ 0))
  have hy₀ : 1 ≤ Y := by linarith
  obtain ⟨hu₀,hv₀,hn,hm⟩ := h.bounds hy₀
  have hm₀ := (Real.one_le_rpow hy₀ (by norm_num : (0:ℝ) ≤ 1/10)).trans hm
  have hm' := le_mul_of_one_le_right (zero_le_one.trans hm₀) hn
  have hn' := le_mul_of_one_le_left (zero_le_one.trans hn) hm₀
  exact ⟨log_box hy hl,hc,hz,hm₀,hn,h.bottom,
    by linarith [h.size], by linarith [h.size], h.top,hu₀,hv₀,h.fac,hu,hv,hg⟩

theorem Range.levels (hy : 1 ≤ Y) (hs : W ≤ Y^Central.overhead) :
    W ≤ low M ∧ low M ≤ 2*Y^4 ∧ low M*W ≤ M ∧ low M*W ≤ N := by
  obtain ⟨_,_,hn,hm⟩ := h.bounds hy
  have hp := zero_lt_one.trans_le hy
  have hm₀ := (Real.one_le_rpow hy (by norm_num : (0:ℝ) ≤ 1/10)).trans hm
  have hm' := le_mul_of_one_le_right (zero_le_one.trans hm₀) hn
  have hm₁ : M ≤ Y^4 := by linarith [h.size]
  have hw : W ≤ low M := hs.trans ((Real.rpow_le_rpow_of_exponent_le hy
    (by norm_num [Central.overhead,Central.base] :
      Central.overhead ≤ (1/10:ℝ)*(1/2400))).trans (below_power hm (by norm_num) hp))
  have hd : low M ≤ Y^(4*(1/2400):ℝ) := by
    rw [Real.rpow_mul hp.le]
    apply Real.rpow_le_rpow (zero_le_one.trans hm₀) _ (by norm_num)
    simpa using hm₁
  have hd' := Real.rpow_le_rpow_of_exponent_le hm₀ (by norm_num : (1/2400:ℝ) ≤ 1)
  rw [Real.rpow_one] at hd'
  have hl : 0 ≤ low M := (Real.rpow_nonneg (zero_le_one.trans hm₀) _)
  have he : low M*W ≤ Y^(1/10:ℝ) := by
    refine (mul_le_mul_of_nonneg_left hs hl).trans
      ((mul_le_mul_of_nonneg_right hd (by positivity)).trans ?_)
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hy (by norm_num [Central.overhead,Central.base])
  exact ⟨hw,hd'.trans (by linarith),he.trans hm,he.trans h.third⟩

end

/-! ## A uniform estimate for the discarded characters alone

The conversion from local logarithms adapts Brice Pouly's
KloostermanComplements.LocalScale (Apache-2.0) to this larger range. -/

theorem localize (h : Range Y U V M N Q)
    (hp : 0 < Y) (hl : 1 ≤ log Y) (hc : 1 ≤ C) (hh : C*10^(required k B₀ A₀) ≤ log Y)
    (hb : OnOne U V N u v G B₀ (required k B₀ A₀) C) :
    OneBias U V N u v G B₀ (errorRate Y k B₀ A₀) := by
  have he : 0 ≤ Y^(1/10:ℝ) := by positivity
  rcases hb with hb|hb|hb
  · exact .inl (hb.mono (he.trans h.first) (scale_ratio hp hl h.first hc hh))
  · exact .inr (.inl (hb.mono (he.trans h.second) (scale_ratio hp hl h.second hc hh)))
  · exact .inr (.inr (hb.mono (he.trans h.third) (scale_ratio hp hl h.third hc hh)))

/-- The nonprincipal correction is uniform even without a height bound on a
or a finite list. One local logarithmic order suffices at any prescribed accuracy. -/
theorem projection_cost (A : ℝ) (k b : ℕ) :
    ∃ j : ℕ, 0 < j ∧ ∀ B C : ℝ, 1 ≤ B → 1 ≤ C →
      ∀ᶠ Y : ℝ in atTop, ∀ {U V M N Q : ℝ} {u v G : ℕ → ℂ},
        Range Y U V M N Q → Mild B k U u → Mild B k V v → Mild B k N G →
        OnOne U V N u v G b j C →
        UniformError Q U V N 1 (low M) u v G (M*N/(log Y)^A) := by
  refine ⟨required k b (⌈A⌉₊+2), Nat.succ_pos _, ?_⟩
  intro B C hB hC
  filter_upwards [eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((2:ℝ)^20)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop B),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (C*10^(required k b (⌈A⌉₊+2)))),
    split_small k b (⌈A⌉₊+2)] with Y hY hl h₁ h₂ h₃
  intro U V M N Q u v G h hu hv hg hb
  have H := h.prepare hY hl hB h₁ hu hv hg
  have he := localize h (by linarith) (le_trans (by norm_num) hl) hC h₂ hb
  obtain ⟨hw,hD,hy,hz⟩ := h.levels (by linarith) h₃
  have hf : 4 ≤ Y^4 := le_trans (by norm_num : (4:ℝ) ≤ 2^4)
    (pow_le_pow_left₀ (by norm_num) hY _)
  have hs : support (Y^4) U V N := support_of (zero_le_one.trans H.left_one)
    (zero_le_one.trans H.right_one) H.npos.le (by rw [h.fac];exact h.size)
  have hp : 0 ≤ errorRate Y k b (⌈A⌉₊+2) := by unfold errorRate; positivity
  exact (H.join hf hs hp (split_ge hl ..) hw hD hy hz he).mono
    (split_total hl H.mpos.le H.npos.le k b (Nat.le_ceil A))

end Siegel
end
end
end Collisions.Projection
