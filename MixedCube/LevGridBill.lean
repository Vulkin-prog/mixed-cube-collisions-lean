module

public import MixedCube.LevPacketCases
public import MixedCube.LevPatchSum

/-! # The number of rectangles and the cost of the thin set -/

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

def step (X s l z : ℝ) := X^(pulse s+l-z-2000*ppm)

theorem chord_real (a b : ℤ) (u v : ℕ) (p : ℕ × ℕ) :
    (chord u v a b p:ℝ) = (a:ℝ)*v*p.1+b*u*p.2 := by
  unfold chord;push_cast;ring

theorem Budget.count_cells (hx : Budget X) (hi : Row (X^pulse s) I₁)
    (hu : Cover X (u:ℝ) (l₀-z₀+ppm)) (ha : |(a₁:ℝ)| ≤ X^ppm) :
    Cover X ((I₁.image (tag (step X s l₀ z₀) ((a₁:ℝ)*u))).card:ℝ) (2003*ppm) := by
  have hp := hx.xp
  have hs : 0 < step X s l₀ z₀ := by unfold step;positivity
  have he (i) (hi' : i ∈ I₁) : |(a₁:ℝ)*u*i| ≤ X^(2002*ppm)*step X s l₀ z₀ := by
    have hh : Cover X (i:ℝ) (pulse s) := ⟨by positivity,hi.high _ hi'⟩
    rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast,step,← Real.rpow_add hp]
    exact (((show Cover X |(a₁:ℝ)| ppm from ⟨by positivity,ha⟩).mul hu hp).mul hh hp).weaken
      hx.one (by linarith) |>.le
  have ht := tag_card hs (Real.one_le_rpow hx.one (by linarith [ppm_pos])) he
  refine ⟨by positivity,ht.trans ?_⟩
  exact ((hx.fix (c:=4) (by norm_num) (by norm_num)).mul (hx.pow _) hp).weaken hx.one
    (by linarith) |>.le

namespace Bench
variable (h : Bench X s l₀ z₀ C n₁ n₂ u v a₁ a₂ I₁ I₂)
include h

theorem step_pos : 0 < step X s l₀ z₀ := Real.rpow_pos_of_pos h.xp _

theorem grids : ((keys (step X s l₀ z₀) ((a₁:ℝ)*v) ((a₂:ℝ)*u) I₁ I₂).card:ℝ) ≤
    X^(4006*ppm) := by
  have hi := h.count_cells h.cross.left h.rightSize.high h.cross.ab
  have hj := h.count_cells h.cross.right h.left.high h.cross.bb
  refine (Nat.cast_le.mpr (card_filter_le ..)).trans ?_
  rw [card_product,Nat.cast_mul]
  exact ((hi.mul hj h.xp).weaken h.one (by linarith)).le

theorem thin_cost (hp : 9/100 ≤ pulse s) :
    Cover X ((thin (step X s l₀ z₀) ((a₁:ℝ)*v) ((a₂:ℝ)*u) I₁ I₂).card:ℝ)
      (2*pulse s-1500*ppm) := by
  have hx := h.xp
  have hi := h.cross.left
  have he : X^(l₀-z₀) ≤ |(a₂:ℝ)*u| := by
    rw [abs_mul,Nat.abs_cast]
    exact h.left.low.trans (le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast Int.one_le_abs h.cross.rb))
  have hl := thin_card h.step_pos ((Real.rpow_pos_of_pos hx _).trans_le he) I₁ I₂ ((a₁:ℝ)*v)
  have hc : Cover X (I₁.card:ℝ) (pulse s) := ⟨by positivity,hi.card (by positivity)⟩
  have hb := ((h.fix (c:=5) (by norm_num) (by norm_num)).mul
    (h.pow (pulse s+l₀-z₀-2000*ppm)) hx).div he hx
  have hm := h.plus h.c1 hb (t₃:=pulse s-1500*ppm)
    (by norm_num [ppm];linarith) (by linarith [ppm_pos])
  exact ⟨by positivity,hl.trans ((hc.mul hm hx).weaken h.one (by linarith)).le⟩

end Bench

end
end
end Collisions.Levels
