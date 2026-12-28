module

public import MixedCube.LevCusps

/-! # Mellin inversion at one modulus of the trace formula -/

namespace Collisions.Levels
open MeasureTheory Filter Erdos287 MaassPoincare KuznetsovRadial SpectralResolution BesselTransform ClassicalDI ClassicalDI.CorrectedBound DIBilinear DIAverage IntervalMean DoubleHeight PairPrimeMoment
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate Topology

variable {N u v : ℕ} {Y Z W P Q A E : ℝ} {a b : ℤ → ℂ}
  {I J : Finset ℤ} {S T : Finset ℕ} {α β : ℕ → ℂ}

open SpectralProbe.ExchangeBudget
variable {hN : 0 < N} {hv : 0 < v} {hu : 0 < u} {hY : 1 ≤ Y} {g : LogTest Y}

variable {C D H L U V X R t s : ℝ} {c q d j m n : ℕ} {a₁ a₂ k₁ k₂ : ℤ}
variable {q₀ c₀ N₀ : ℕ+}
open Finset
open IntervalMean (logPhase logPhase_norm unitPhase unitPhase_norm)
variable {x y : ℝ} {a₃ k₃ : ℤ}
variable {w : MixedModulus u v} {minus : Bool}

def kernel (C : ℝ) (u v : ℕ) (m n : ℤ) :=
  ∑ c ∈ active u v C, (weight (c/C):ℂ)*klo c u m n

def atom (w : MixedModulus u v) (g : LogTest Y) (m n : ℤ) :=
  star (mixedKloostermanSum w m n) *
    ((1 / mixedRealModulus w : ℝ) • g.physical (mixedPhysicalArgument n m w))

def center (P Q : ℝ) (m n : ℕ) (t : ℝ) :=
  den t * pivot P Q t * logPhase (rad t) m * logPhase (rad t) n

theorem Arch.atom_eq (h : Arch u C P Q Y) (w : MixedModulus u v) (hm : 0 < m) (hn : 0 < n)
    (minus : Bool) (t : ℝ) :
    center P Q m n t * atom w (h.test t) (freq minus m) n =
      atom w (typeISecondWideBump DICutoff.order Y h.high) (freq minus m) n *
        (geometricMellinPhase t (base w / C)*den t) := by
  simp only [atom,Complex.real_smul,center]
  linear_combination -(star (mixedKloostermanSum w (freq minus m) n) *
    ((1/mixedRealModulus w:ℝ):ℂ) * den t) * (h.factor w hm hn minus t)

open scoped FourierTransform

theorem den_mellin (x : ℝ) :
    Integrable (fun t => geometricMellinPhase t x * den t) := by
  have hc : Continuous den := (𝓕 (typeISecondLogPhiSchwartz DICutoff.order)).continuous
  have hh : Continuous (fun t => geometricMellinPhase t x * den t) := by
    unfold geometricMellinPhase; fun_prop
  refine den_int.norm.mono' hh.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  simp [geometricMellinPhase,Complex.norm_exp]

theorem Arch.atom_int (h : Arch u C P Q Y) (w : MixedModulus u v) (hm : 0 < m)
    (hn : 0 < n) (minus : Bool) :
    Integrable (fun t => center P Q m n t * atom w (h.test t) (freq minus m) n) := by
  simp_rw [h.atom_eq w hm hn minus]
  exact (den_mellin _).const_mul _

theorem Arch.invert (h : Arch u C P Q Y) (w : MixedModulus u v)
    (hm : P ≤ (m:ℝ)) (hm' : (m:ℝ) ≤ 2*P) (hn : Q ≤ (n:ℝ)) (hn' : (n:ℝ) ≤ 2*Q) (minus : Bool) :
    ((Real.sqrt u*C:ℝ):ℂ) * (∫ t, center P Q m n t * atom w (h.test t) (freq minus m) n) =
      (weight (base w / C):ℂ) * klo (base w) u (freq minus m) n := by
  have hm₀ : 0 < m := by exact_mod_cast h.pp.trans_le hm
  have hn₀ : 0 < n := by exact_mod_cast h.qp.trans_le hn
  have hc := h.cp
  have hu := h.up
  have hb := base_pos w
  have hh := typeISecondLogPhi_mellin_inverse DICutoff.order
    (by positivity : 0 < (base w:ℝ)/C)
  simp_rw [h.atom_eq w hm₀ hn₀ minus]
  unfold den
  rw [integral_const_mul,← hh,DICutoff.schwartzPhi_apply,weight,atom,mixed_eq]
  rw [show DICutoff.phi DICutoff.order (base w / C) = cutoff (base w / C) by rfl]
  by_cases hw : cutoff (base w / C) = 0
  · simp [hw]
  rw [typeISecondWideBump_physical_one _ h.high
    (mixedPhysicalArgument_pos h.up (by exact_mod_cast hn₀.ne') (freq_ne minus hm₀) w)
    (h.window hm hm' hn hn' hw minus),Complex.real_smul]
  change ((Real.sqrt u*C:ℝ):ℂ) * (klo _ _ _ _ *
    (((1/(Real.sqrt u*base w):ℝ):ℂ) * _) * _) = _
  push_cast
  field_simp

end
end
end Collisions.Levels
