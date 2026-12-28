module

public import MixedCube.LevAtLevel
public import MixedCube.LevReciprocal

/-! # Logarithmic modulation of an interval Fourier sum -/

namespace Collisions.Levels
open MeasureTheory Filter Erdos287 MaassPoincare KuznetsovRadial SpectralResolution BesselTransform ClassicalDI ClassicalDI.CorrectedBound DIBilinear DIAverage IntervalMean DoubleHeight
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
open FreeNumerator (Segment Logs phase box upto cover cover_mem cover_pos mem_box circ
  phase_add phase_sub phase_neg phase_norm phase_nat_mul)


theorem module_segment (hs : Segment P S) (hS : S.Nonempty) :
    ∃ i j : ℕ, S = Finset.Ico i (j+1) ∧ i ≤ j ∧ i ∈ S ∧ j ∈ S := by
  let i := S.min' hS
  let j := S.max' hS
  have hi := S.min'_mem hS
  have hj := S.max'_mem hS
  refine ⟨i,j,?_,S.min'_le _ hj,hi,hj⟩
  ext n
  rw [mem_Ico]
  exact ⟨fun h => ⟨S.min'_le _ h,Nat.lt_succ_iff.mpr (S.le_max' _ h)⟩,
    fun h => hs.between _ hi _ hj _ h.1 (Nat.lt_succ_iff.mp h.2)⟩

theorem modulate_segment (hp : 0 < P) (hs : Segment P S) {B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ I ⊆ S, Segment P I → ‖∑ j ∈ I, α j‖ ≤ B) (t : ℝ) :
    ‖∑ j ∈ S, logPhase t j * α j‖ ≤ (1+|t|)*B := by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty,norm_zero];positivity
  obtain ⟨i,j,hij,he,hi,hj⟩ := module_segment hs h
  have hl := hp.trans ((mem_box hp.le).mp (hs.sub hi)).1
  have hr := ((mem_box hp.le).mp (hs.sub hj)).2
  have hh : (i:ℝ) + ((j+1-i-1:ℕ):ℝ) ≤ 2*i := by
    rw [show j+1-i-1 = j-i by omega,Nat.cast_sub he]
    linarith [((mem_box hp.le).mp (hs.sub hi)).1]
  have hv (k : ℕ) (hk : k ≤ j+1-i) :
      ‖∑ a ∈ Finset.range k, α (i+a)‖ ≤ B := by
    rw [← Nat.add_sub_cancel_left i k,← sum_Ico_eq_sum_range]
    have hi' : Finset.Ico i (i+k) ⊆ S := by
      rw [hij];exact Ico_subset_Ico le_rfl (by omega)
    exact hu _ hi' ⟨hi'.trans hs.sub,fun a ha b hb k hk he =>
      mem_Ico.mpr ⟨(mem_Ico.mp ha).1.trans hk,he.trans_lt (mem_Ico.mp hb).2⟩⟩
  have ht := norm_sum_range_logPhase_smul_le _ t hl _ hh hb hv
  rw [hij,sum_Ico_eq_sum_range]
  simp only [Nat.cast_add]
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ hb)
  exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _)
    ((Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by norm_num)))

theorem peak_segment (hp : 0 < P) (hs : Segment P S) (x : ℝ) :
    ‖∑ i ∈ S, phase (i*x)‖ ≤ amplifier (2*P) x := by
  have h : ‖∑ i ∈ S, phase (i*x)‖ ≤ 2*P := by
    refine (norm_sum_le ..).trans ?_
    have hh := FreeNumerator.card_box hp.le
    simpa only [phase_norm,sum_const,nsmul_eq_mul,mul_one] using
      (Nat.cast_le.mpr (card_le_card hs.sub)).trans hh
  unfold amplifier
  split
  · exact h
  next he =>
    have hg := FreeNumerator.geometric hs x
    have hc : 0 < circ x := lt_of_le_of_ne (abs_nonneg _) (Ne.symm he)
    exact le_min h (by rw [← one_div,le_div_iff₀ hc];nlinarith [norm_nonneg (∑ i ∈ S, phase (i*x))])

end
end
end Collisions.Levels
