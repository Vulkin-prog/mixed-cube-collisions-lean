module

public import MixedCube.SharpDeterminant
public import KloostermanComplements.AvoidPrime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A common subpower allowance for all the determinant inputs -/

namespace Collisions.Determinant
open Finset Real Filter Complements Plane Columns Sampling.Cubes Peaks
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators Topology ComplexConjugate

variable {ι κ K : Type*} {m n j k r p d : ℕ} {S T : Finset Point}
  {X Y L R U V W H N M ε δ σ J D B : ℝ} {a b : ℤ} {x y z : Point}

variable {q g e c r₀ : ℕ} {u t s D₀ : ℤ} {T A C K₀ E ρ Z I P : ℝ} {β α w v : Point}

variable {G : Finset Gate} {b₁ : Gate} {Ω : Finset Point} {ω : Point → Point} {Q : Quad p}

variable {C₀ F : Tube} {b₂ : Gate} {δ₁ : ℤ}

variable {f : ℝ} {a₁ a₂ : ℝ} {i : Fin F.levels}

variable [NeZero m] {R₀ : Finset (Residue m)} {I₀ : Finset ℤ}
  {j₀ : ZMod m} {τ : Residue m} {v₀ : (ZMod m)ˣ}

variable {W₀ : Point → Point → ℂ} {χ : Point → ℂ}


structure Reserve (L Y U : ℝ) : Prop where
  large : 1000000 ≤ L
  scale : Y = L^4800
  ample : 1000000 ≤ U
  counts : Budget Y U
  logs : (1000000*(1+log L))^1024 ≤ U
  modes : ModeRule L U

theorem reserve_eventually (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, Reserve L (L^4800) (L^ε) := by
  have hh : Tendsto (fun L : ℝ => L^4800) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [eventually_ge_atTop (1000000:ℝ),
    (tendsto_rpow_atTop he).eventually (eventually_ge_atTop (1000000:ℝ)),
    hh.eventually (budget_eventually (by positivity : 0 < ε/4800)),
    Graph.log_cost (by positivity : 0 < ε/2048) 1,
    eventually_rpow_dominates 1000000 (show ε/2048 < ε/1024 by linarith),
    eventually_rule he] with L hl hu h h₁ h₂ h₃
  have ho : 1 ≤ L := by linarith
  have hp := zero_lt_one.trans_le ho
  refine ⟨hl,rfl,hu,?_,?_,h₃⟩
  · rw [← Real.rpow_natCast_mul hp.le,show ((4800:ℕ):ℝ)*(ε/4800) = ε by norm_num;ring] at h
    exact h
  have := Real.log_nonneg ho
  refine (pow_le_pow_left₀ (by positivity)
    ((mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 1000000)).trans h₂) 1024).trans_eq ?_
  rw [← Real.rpow_mul_natCast hp.le,show ε/1024*((1024:ℕ):ℝ) = ε by norm_num]

namespace Reserve
variable (h : Reserve L Y U)
include h

theorem one : 1 ≤ L := by linarith [h.large]
theorem pos : 0 < L := zero_lt_one.trans_le h.one
theorem ytwo : 2 ≤ Y := by
  rw [h.scale];exact (show 2 ≤ L by linarith [h.large]).trans (le_self_pow₀ h.one (by decide))
theorem log_le : 1000000*(1+log L) ≤ U :=
  (le_self_pow₀ (by linarith [Real.log_nonneg h.one]) (by decide : (1024:ℕ) ≠ 0)).trans h.logs

theorem log_range (hn : (n:ℝ) ≤ Y^20) : log n ≤ 96000*log L := by
  by_cases hn' : n = 0
  · simp [hn',Real.log_nonneg h.one]
  have ha := Real.log_le_log (by positivity : (0:ℝ) < n) hn
  rw [h.scale,← pow_mul,Real.log_pow] at ha
  norm_num at ha
  exact ha

theorem fee_le (hn : (n:ℝ) ≤ Y^20) :
    Sampling.Arc.fee n ≤ 1000000*(1+log L) := by
  unfold Sampling.Arc.fee
  linarith [h.log_range hn,Real.log_nonneg h.one]

theorem over (hn : (n:ℝ) ≤ Y^10) (hk : k ≤ 1024) : overhead n^k ≤ U := by
  have hy : 2 ≤ Y^10 := h.ytwo.trans (le_self_pow₀ h.counts.scale (by decide))
  have hs : (↑(2*n+1:ℕ):ℝ) ≤ Y^20 := by
    push_cast
    have hu : 3 ≤ Y^10 :=
      (show (3:ℝ) ≤ 2^2 by norm_num).trans ((pow_le_pow_left₀ (by norm_num) h.ytwo 2).trans
        (pow_le_pow_right₀ h.counts.scale (by decide)))
    rw [show (20:ℕ) = 10*2 by rfl,pow_mul]
    nlinarith
  exact ((pow_le_pow_right₀ (one_le_overhead n) hk).trans
    (pow_le_pow_left₀ (zero_le_one.trans (one_le_overhead _)) (h.fee_le hs) _)).trans h.logs

theorem harmonic (hn : (n:ℝ) ≤ Y^20) : harmonicMass n ≤ U :=
  (harmonic_upper _).trans (by linarith [h.log_range hn,h.log_le,Real.log_nonneg h.one])

theorem select (hn : D₀ ≠ 0) (hd : |(D₀:ℝ)| ≤ Y^4) :
    ∃ p₁ : ℕ, p₁.Prime ∧ Axes.PrimeBand L p₁ ∧ L^2304 ≤ (p₁:ℝ) ∧ (D₀:ZMod p₁) ≠ 0 := by
  have ho := h.one
  have hp := h.pos
  have hs : |(D₀:ℝ)| < (L^2304)^9 := by
    refine hd.trans_lt ?_
    rw [h.scale,← pow_mul,← pow_mul]
    exact pow_lt_pow_right₀ (by linarith [h.large]) (by decide)
  obtain ⟨q,hq,hl,hu,hd⟩ := avoiding 9 (one_le_pow₀ ho) hn hs
  refine ⟨q,hq,⟨by linarith [h.large],(pow_le_pow_right₀ ho (by decide)).trans hl.le,
    hu.trans ?_⟩,hl.le,mt (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hd⟩
  rw [show (2305:ℕ) = 2304+1 by rfl,pow_succ' L 2304]
  exact mul_le_mul_of_nonneg_right (by linarith [h.large] : (2:ℝ)^9 ≤ L) (pow_nonneg hp.le _)

end Reserve

end
end
end Collisions.Determinant
