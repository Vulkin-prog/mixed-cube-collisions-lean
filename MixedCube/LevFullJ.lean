module

public import MixedCube.LevLive

/-! # Rejoining dyads of the second frequency and allowing both signs -/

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

theorem klo_pair_neg (c n : ℕ) (a b : ℤ) :
    klo c n (-a) (-b) = klo c n a b := by
  by_cases h : 0 < c
  · have : NeZero c := ⟨h.ne'⟩
    rw [klo_eq,klo_eq,Kloosterman.sum,Kloosterman.sum]
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun u => ?_
    simp [neg_mul]
  simp [klo,h]

theorem kernel_neg (C : ℝ) (n₁ n₂ : ℕ) (a b : ℤ) :
    kernel C n₁ n₂ a (-b) = kernel C n₁ n₂ (-a) b := by
  have he := fun c => klo_pair_neg c n₁ (-a) b
  simp only [neg_neg] at he
  simp only [kernel,he]

namespace Bench
variable (h : Bench X s l₀ z₀ C n₁ n₂ u v a₁ a₂ I₁ I₂)
include h

theorem price_interval (hd : DenRange X s d₁)
    (ht : Row (X^jHigh s l₀) T) (hl : 0 < d) (hu : (d:ℝ) ≤ X^ppm)
    (k k₁ k₂ : ℤ) :
    ‖∑ p ∈ I₁ ×ˢ I₂ with chord u v a₁ a₂ p ≠ 0, duet d k₁ k₂ p *
      ∑ j ∈ T, rational k d₁ j * kernel C n₁ n₂ (chord u v a₁ a₂ p) j‖ ≤
      X^(2*s+z₀/2-392*ppm) := by
  have hx := h.xp
  have hu' : X^jHigh s l₀ ≤ X^20 :=
    (h.order h.junit).trans ((Real.rpow_one X).le.trans (le_self_pow₀ h.one (by decide)))
  have he (j) (hj : j ∈ T) := And.intro (ht.pos _ hj) (ht.high _ hj)
  simp_rw [mul_sum]
  rw [sum_comm,show 2*s+z₀/2-392*ppm = 2*ppm+(2*s+z₀/2-394*ppm) by ring]
  refine sum_dyads (f₀:=id) h.toAmbient (by positivity) hu' he ?_
  intro Q hQ hQ'
  have hq : JRange X s l₀ Q (Real.logb X Q) := by
    have hh := Real.rpow_logb hx h.xp'.ne' ((Real.rpow_pos_of_pos hx _).trans_le hQ)
    exact ⟨hh.symm,(Real.rpow_le_rpow_left_iff h.xp').mp (hQ.trans_eq hh.symm),
      (Real.rpow_le_rpow_left_iff h.xp').mp (hh.trans_le hQ')⟩
  have hs : Segment Q (T.filter fun j => id j ∈ box Q) := by
    have hp := ((Real.rpow_pos_of_pos hx _).trans_le hQ).le
    simp only [id_eq]
    refine ⟨fun _ hj => (mem_filter.mp hj).2,?_⟩
    intro i hi j hj r hr hr'
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨ht.convex _ hi _ hj _ hr hr',
      (mem_box hp).mpr ⟨((mem_box hp).mp hi').1.trans_le (Nat.cast_le.mpr hr),
      (Nat.cast_le.mpr hr').trans ((mem_box hp).mp hj').2⟩⟩
  rw [sum_comm]
  simpa only [mul_sum] using h.price_live hq hd hs hl hu k k₁ k₂

theorem price_signed (hd : DenRange X s d₁)
    (ht : Row (X^jHigh s l₀) T) (hl : 0 < d) (hu : (d:ℝ) ≤ X^ppm)
    (k k₁ k₂ : ℤ) (minus : Bool) :
    ‖∑ p ∈ I₁ ×ˢ I₂ with chord u v a₁ a₂ p ≠ 0, duet d k₁ k₂ p *
      ∑ j ∈ T, rational k d₁ j * kernel C n₁ n₂ (chord u v a₁ a₂ p) (freq minus j)‖ ≤
      X^(2*s+z₀/2-392*ppm) := by
  cases minus
  · exact h.price_interval hd ht hl hu k k₁ k₂
  have he (p) : chord u v (-a₁) (-a₂) p = -chord u v a₁ a₂ p := by unfold chord;ring
  simpa only [freq,↓reduceIte,kernel_neg,he,neg_ne_zero] using
    h.negated.price_interval hd ht hl hu k k₁ k₂

end Bench

end
end
end Collisions.Levels
