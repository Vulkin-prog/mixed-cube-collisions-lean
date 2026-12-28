module

public import MixedCube.LevMellin

/-! # Scale and support at the two cusps -/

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

structure Arch (u : ℕ) (C P Q Y : ℝ) : Prop where
  up : 0 < u
  cp : 0 < C
  pp : 0 < P
  qp : 0 < Q
  high : 100 * Real.exp 6 ≤ Y
  eq : 4*Real.pi*Y*Real.sqrt (P*Q) = Real.sqrt u*C

theorem Arch.one (h : Arch u C P Q Y) : 1 ≤ Y := by
  linarith [h.high,Real.add_one_le_exp (6:ℝ)]

theorem Arch.yp (h : Arch u C P Q Y) : 0 < Y := zero_lt_one.trans_le h.one

def base (w : MixedModulus u v) := v*w.val

theorem base_pos (w : MixedModulus u v) : 0 < base w := w.property.1

theorem freq_abs (minus : Bool) (m : ℕ) : (freq minus m).natAbs = m := by
  cases minus <;> simp [freq]

theorem freq_ne (minus : Bool) (hm : 0 < m) : freq minus m ≠ 0 :=
  Int.natAbs_pos.mp ((freq_abs minus m).symm ▸ hm)

theorem arg_eq (w : MixedModulus u v) (m n : ℕ) (minus : Bool) :
    mixedPhysicalArgument n (freq minus m) w =
      4*Real.pi*Real.sqrt ((n:ℝ)*m)/(Real.sqrt u*base w) := by
  rw [mixedPhysicalArgument,freq_abs,Int.natAbs_natCast];rfl

theorem Arch.ratio (h : Arch u C P Q Y) (w : MixedModulus u v) (m n : ℕ) (minus : Bool) :
    Y * mixedPhysicalArgument n (freq minus m) w * (base w / C) =
      Real.sqrt ((n:ℝ)*m) / Real.sqrt (P*Q) := by
  have hc := h.cp
  have hp := h.pp
  have hq := h.qp
  have hb := base_pos w
  have hu := h.up
  rw [arg_eq]
  field_simp
  linear_combination Real.sqrt ((n:ℝ)*m) * h.eq

theorem Arch.window (h : Arch u C P Q Y) (hm : P ≤ (m:ℝ)) (hm' : (m:ℝ) ≤ 2*P)
    (hn : Q ≤ (n:ℝ)) (hn' : (n:ℝ) ≤ 2*Q) (hw : cutoff (base w / C) ≠ 0) (minus : Bool) :
    -2 ≤ Real.log (Y*mixedPhysicalArgument n (freq minus m) w) ∧
      Real.log (Y*mixedPhysicalArgument n (freq minus m) w) ≤ 4 := by
  have hp := h.pp
  have hq := h.qp
  have ha := h.yp
  have hb := mixedPhysicalArgument_pos h.up
    (by exact_mod_cast (hq.trans_le hn).ne' : (n:ℤ) ≠ 0)
    (freq_ne minus (by exact_mod_cast hp.trans_le hm)) w
  have he := h.ratio w m n minus
  have hl : 1 ≤ Real.sqrt ((n:ℝ)*m)/Real.sqrt (P*Q) := by
    rw [one_le_div (by positivity),mul_comm P]
    exact Real.sqrt_le_sqrt (mul_le_mul hn hm hp.le (by positivity))
  have hr : Real.sqrt ((n:ℝ)*m)/Real.sqrt (P*Q) ≤ 2 := by
    rw [div_le_iff₀ (by positivity),← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2),
      ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt ((mul_le_mul hn' hm' (by positivity) (by positivity)).trans_eq (by ring))
  rw [← he] at hl hr
  have ha' := mul_pos ha hb
  obtain ⟨hl',hr'⟩ := cutoff_nonzero hw
  exact typeISecond_log_window ha' (by nlinarith) (by nlinarith)

end
end
end Collisions.Levels
