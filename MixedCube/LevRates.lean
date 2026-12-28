module

public import MixedCube.LevMixed

/-! # Trading level, height and energy for a uniform column bound -/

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
open FreeNumerator (Segment Logs phase box upto cover cover_mem cover_pos mem_box circ
  phase_add phase_sub phase_neg phase_norm phase_nat_mul)


theorem priced (hN : 0 < N) (hp : 0 < P) (hy : 1 ≤ Y)
    (hs : S ⊆ box P)
    (hA : ∑ i ∈ S, ‖α i‖^2 ≤ A) (he : 0 ≤ E)
    (hh : ∀ c ∈ moduli N P Y, ∀ s t : ℝ,
      ‖rawSquare (positive hN*c:ℕ+) S (scaled α s) t‖ ≤ E*(1+|s|)^4*(1+|t|)^4) :
    Priced hN P Y S α (envelope N P Y A E) := by
  intro s
  have ha : 0 ≤ A := le_trans (sum_nonneg fun _ _ => sq_nonneg _) hA
  have hm : 1 ≤ (1+|s|)^4 := one_le_pow₀ (by simp)
  have he' : envelope N P Y A E*(1+|s|)^4 =
      envelope N P Y (A*(1+|s|)^4) (E*(1+|s|)^4) := by unfold envelope; ring
  rw [he']
  apply paid hN hp hy hs _ (by positivity) (fun c hc => hh c hc s)
  simpa only [scaled_norm] using hA.trans (le_mul_of_one_le_right ha hm)

theorem basic (hN : 0 < N) (hp : 0 < P) (hy : 1 ≤ Y)
    (hs : S ⊆ box P) (hA : ∑ i ∈ S, ‖α i‖^2 ≤ A) (hb : 100000*(P*Y) < N) :
    Priced hN P Y S α (envelope N P Y A 0) := by
  apply priced hN hp hy hs hA le_rfl
  intro c hc
  have he : N ≤ ((positive hN*c:ℕ+):ℕ) := Nat.le_mul_of_pos_right _ c.pos
  exact False.elim ((not_le.mpr hb) ((Nat.cast_le.mpr he).trans (modulus_high hN hc)))

def fee (Z P : ℝ) (N : ℕ) := 16*Z^2*((2*P)^2+100000*(P*N))

theorem rational_priced (hx : Scope X Z) (hN : 0 < N) (hp : 0 < P) (hs : Segment P S)
    (hd : 0 < d) (hdN : d < N) (hy : 1 ≤ Y) (hdy : Y*d ≤ N)
    (hX : (100000*(P*N))^2 ≤ X^20) (k : ℤ) :
    Priced hN P Y S (fun i => conj (rational k d i)) (envelope N P Y (2*P) (fee Z P N)) := by
  rw [rational_conj]
  refine priced hN hp hy hs.sub ?_ (by unfold fee; positivity) ?_
  · simpa only [rational,phase_norm,one_pow,sum_const,nsmul_eq_mul,mul_one] using
      (Nat.cast_le.mpr (card_le_card hs.sub)).trans (FreeNumerator.card_box hp.le)
  intro c hc s t
  have he : ((positive hN*c:ℕ+):ℝ)*d ≤ 100000*(P*N) := by
    refine (mul_le_mul_of_nonneg_right (modulus_high hN hc) (Nat.cast_nonneg d)).trans ?_
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdy hp.le) (by norm_num)
  have hc' : d < ((positive hN*c:ℕ+):ℕ) := hdN.trans_le
    (Nat.le_mul_of_pos_right _ c.pos)
  refine (raw_peak hx hp hs hd hc' ((pow_le_pow_left₀ (by positivity) he 2).trans hX)
    (-k) s t).trans ?_
  unfold fee
  gcongr <;> norm_num

end
end
end Collisions.Levels
