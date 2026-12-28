module

public import MixedCube.LevRegime

/-! # The scales of a smoothed Kloosterman packet -/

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
variable {r i : ℕ} {a₄ : ℤ} {S₂ S₃ : Finset (ℕ × ℕ)} {f₂ : ℕ × ℕ → ℕ}
    {a₂' : ℕ × ℕ → ℂ} {i₁ i₂ : ℕ} {p₁ p₂ : ℕ × ℕ} {I₁ I₂ : Finset ℕ}
    {B F M G : ℝ}
open FreeNumerator (Segment Logs phase box upto cover cover_mem cover_pos mem_box circ
  phase_add phase_sub phase_neg phase_norm phase_nat_mul)

open Complements.Central (Cover)
open Progressions (Ambient Between SplitSize)
variable {s₁ s₂ t₁ t₂ t₃ γ θ₀ ξ₀ h₀ l₀ z₀ j₀ σ δ₀ ρ ν Y₀ N₁ P₀ Q₀ L₀ M₀ : ℝ}
    {n₁ n₂ d₁ d₂ u₁ u₂ r₁ c₁ g₀ : ℕ}
variable {z₁ Δ κ₀ : ℝ} {a₅ b₁ b₂ : ℤ}

structure Survey (X s l z C : ℝ) (n₁ n₂ : ℕ) : Prop extends Budget X, Regime s l z where
  modulus : Between X C (s-4*ppm) (s+4*ppm)
  level : Between X n₁ (2*l-z) (2*l-z+8*ppm)
  extra : 0 < n₂
  cop : n₁.Coprime n₂
  upper : ((n₁*n₂:ℕ):ℝ) ≤ X

def PitchRange (X s l z P : ℝ) := Between X P (-ppm) (pHigh s l z)
def JRange (X s l Q j : ℝ) := Q = X^j ∧ -ppm ≤ j ∧ j ≤ jHigh s l
def DenRange (X s : ℝ) (d : ℕ) := 0 < d ∧ Cover X d (s-1/2+8*ppm)

def firstHeight (X P γ : ℝ) (n₁ : ℕ) := (n₁:ℝ)*X^γ/(1000000*P)
def secondHeight (N d : ℕ) := (N:ℝ)/d

namespace Survey
variable (h : Survey X s l₀ z₀ C n₁ n₂)
include h

theorem xp' : 1 < X := by linarith [h.large]

theorem modpos : 0 < C := h.modulus.pos h.xp

theorem gt : 1 < n₁ := by
  have hh := h.toAmbient.low h.level.low (show ppm ≤ 2*l₀-z₀ by
    linarith [h.minlevel,show ppm ≤ 1/1000 by norm_num [ppm]])
  exact_mod_cast (show (1:ℝ) < n₁ by linarith [h.two])

theorem npos : 0 < n₁ := Nat.zero_lt_of_lt h.gt
theorem fullpos : 0 < n₁*n₂ := Nat.mul_pos h.npos h.extra
theorem lift : n₁ ≤ n₁*n₂ := Nat.le_mul_of_pos_right _ h.extra
theorem lowN : X^(2*l₀-z₀) ≤ ((n₁*n₂:ℕ):ℝ) := h.level.low.trans (Nat.cast_le.mpr h.lift)
theorem topN : Cover X (n₁:ℝ) 1 :=
  ⟨by positivity,((Nat.cast_le.mpr h.lift).trans h.upper).trans_eq (Real.rpow_one X).symm⟩

theorem height_aux (hp : PitchRange X s l₀ z₀ P) (hg : 0 ≤ γ) :
    1 ≤ firstHeight X P γ n₁ := by
  have hP := Between.pos hp h.xp
  unfold firstHeight
  rw [one_le_div (by positivity)]
  have he := (h.fix (c:=1000000) (by norm_num) (by norm_num)).mul (Between.high hp) h.xp
  exact (h.toAmbient.high he h.level.low (by linarith [h.pmax,ppm_pos])).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h.one hg))

theorem payout (hp : 0 < P) (γ : ℝ) :
    100000*(P*firstHeight X P γ n₁) < (n₁:ℝ)*X^γ := by
  have hx := h.xp
  have ht := h.npos
  unfold firstHeight
  field_simp
  norm_num

theorem height_top (hp : PitchRange X s l₀ z₀ P) (hg : γ ≤ 75/1000) :
    firstHeight X P γ n₁ ≤ X^8 := by
  have hx := h.xp
  have hh := (Between.pos hp hx).le
  have hl : X^(-ppm) ≤ 1000000*P := (Between.low hp).trans (by linarith)
  have he := (h.topN.mul (h.pow γ) hx).div hl hx
  rw [← Real.rpow_natCast]
  exact (he.weaken h.one (show 1+γ- -ppm ≤ 8 by norm_num [ppm]; linarith)).le

end Survey

end
end
end Collisions.Levels
