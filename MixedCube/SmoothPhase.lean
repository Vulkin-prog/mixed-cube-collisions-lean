module

public import MixedCube.ShortModel
public import MixedCube.LayerFaces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Differentiating a real logarithmic phase while preserving compact support -/

namespace Collisions.Separate
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Mellin Model Filter MeasureTheory Layers Mass
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology

variable {ι α β : Type*} {m R u v n q p j d l k : ℕ} {a D B M X Y T K H L E A C δ t y h : ℝ}
    {S : Finset ι} {W Ψ Φ : ℝ → ℂ} {f g : α → ℂ} {σ : α → α}
    {x : ZMod p} {F G : ZMod p → ℂ} {ξ : ZMod q}


structure Bump (Ψ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ
  support : ∀ x, Ψ x ≠ 0 → x ∈ Set.Icc (1/2:ℝ) 5

theorem bump_windows (hw : Arc.Windows W Ψ) : Bump Ψ := ⟨hw.smooth_all,hw.range⟩

theorem Bump.compact (h : Bump Ψ) : HasCompactSupport Ψ :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx => h.support x hx

theorem Bump.off (h : Bump Ψ) (hy : y ∉ Set.Icc (1/2:ℝ) 5) : Ψ =ᶠ[𝓝 y] fun _ => 0 :=
  (isClosed_Icc.isOpen_compl.eventually_mem hy).mono fun x hx =>
    not_ne_iff.mp fun he => hx (h.support x he)

theorem Bump.derivative (h : Bump Ψ) : Bump (deriv Ψ) := by
  refine ⟨(contDiff_infty_iff_deriv.mp h.smooth).2,fun x hx => ?_⟩
  by_contra he
  exact hx ((h.off he).deriv_eq.trans (deriv_const ..))

def scaled (Ψ : ℝ → ℂ) (x : ℝ) :=
  Ψ x * ((x⁻¹:ℝ):ℂ) * (2 * Real.pi * Complex.I)

theorem Bump.rescale (h : Bump Ψ) : Bump (scaled Ψ) := by
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst x
      refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [h.off (y := 0) (by norm_num)] with y hy
      simp only [scaled,hy,zero_mul]
    have hh : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : ℝ => u⁻¹) x := by fun_prop (disch := assumption)
    exact (h.smooth.contDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x hh)).mul
      contDiffAt_const
  intro x hx
  exact h.support _ fun hz => hx (by simp [scaled,hz])

def osc (Ψ : ℝ → ℂ) (t x : ℝ) := Ψ x * additive (t * log x)

theorem osc_norm (Ψ : ℝ → ℂ) (t x : ℝ) : ‖osc Ψ t x‖ = ‖Ψ x‖ := by
  rw [osc,norm_mul,additive_norm,mul_one]

theorem Bump.osc_deriv (h : Bump Ψ) (t x : ℝ) :
    HasDerivAt (osc Ψ t) (osc (deriv Ψ) t x + t * osc (scaled Ψ) t x) x := by
  by_cases hx : x = 0
  · subst x
    have hc : (0:ℝ) ∉ Set.Icc (1/2:ℝ) 5 := by norm_num
    have he := (h.derivative.off hc).eq_of_nhds
    simp only [osc,he,scaled,inv_zero,Complex.ofReal_zero,zero_mul,mul_zero,add_zero]
    refine (hasDerivAt_const _ (0:ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [h.off hc] with y hy
    simp only [osc,hy,zero_mul]
  have he := (((((Real.hasDerivAt_log hx).const_mul t).ofReal_comp).mul_const
    (2 * Real.pi * Complex.I)).cexp)
  convert ((contDiff_infty_iff_deriv.mp h.smooth).1 x).hasDerivAt.mul he using 1
  · rfl
  unfold osc scaled additive
  push_cast
  ring

end
end
end Collisions.Separate
