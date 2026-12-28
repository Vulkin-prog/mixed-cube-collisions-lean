module

public import MixedCube.LevelEnergy
public import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMellin00

/-! # Regular and exceptional costs for each sign -/

namespace Collisions.Levels
open MeasureTheory Set Filter Erdos287 MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform ClassicalDI ClassicalDI.CorrectedBound DIBilinear DIAverage IntervalMean
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate Topology

variable {N u v : ℕ} {Y Z W P Q A E : ℝ} {a b : ℤ → ℂ}
  {I J : Finset ℤ} {S T : Finset ℕ} {α β : ℕ → ℂ}


open SpectralProbe.ExchangeBudget

structure Ticket (hN : 0 < N) (P Y : ℝ) (I : Finset ℤ) (a : ℤ → ℂ) (A : ℝ) : Prop where
  scale : 0 < P
  height : 0 < Y
  nz : ∀ n ∈ I, n ≠ 0
  supports : ∀ n ∈ I, (n.natAbs:ℝ) ≤ 2*P
  bound : energy hN P Y I a nz ≤ A

variable {hN : 0 < N}

theorem Ticket.regular (h : Ticket hN P Y I a A) :
    (1+P/N) * coefficientMass I a ≤ A := by
  refine le_trans ?_ h.bound
  unfold energy
  refine le_add_of_le_of_nonneg ?_ (surfaceMass_nonneg hN h.height.le I a h.nz)
  rw [mul_assoc]
  have hp := h.scale
  have ha := coefficientMass_nonneg I a
  exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by norm_num))

theorem Ticket.nn (h : Ticket hN P Y I a A) : 0 ≤ A := by
  have hp := h.scale
  exact (mul_nonneg (by positivity) (coefficientMass_nonneg I a)).trans h.regular

theorem Ticket.neg (h : Ticket hN P Y I a A) :
    Ticket hN P Y (I.image (fun i => -i)) (fun i => conj (a (-i))) A := by
  have hn := SpectralProbe.Conjugation.negate_nonzero I h.nz
  refine ⟨h.scale,h.height,hn,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    simpa using h.supports i hi
  have hb := h.bound
  rw [energy,MellinBudget.surfaceMass_negate] at hb
  unfold energy coefficientMass
  rw [Finset.sum_image (Set.injOn_of_injective neg_injective)]
  simpa only [neg_neg,starRingEnd_apply,norm_star,coefficientMass] using hb

theorem Ticket.of_square (hN : 0 < N) (hp : 0 < P) (hy : 1 ≤ Y)
    (hi : ∀ n ∈ I, 0 < n) (hu : ∀ n ∈ I, (n.natAbs:ℝ) ≤ 2*P)
    (hm : coefficientMass I a ≤ A)
    (hs : ‖square hN hy I a (fun n h => (hi n h).ne')‖ ≤ E) :
    Ticket hN P Y I a ((Real.exp 301000+16*regularCost Y)*(1+P/N)*A+16*E) := by
  refine ⟨hp,zero_lt_one.trans_le hy,fun n h => (hi n h).ne',hu,?_⟩
  have hb := single_level hN hy hp I a hi hu
  have hl := Real.log_nonneg (show 1 ≤ 2*Y by linarith)
  have hc : 0 ≤ regularCost Y := by unfold regularCost;positivity
  unfold energy
  refine (add_le_add (mul_le_mul_of_nonneg_left hm (by positivity)) (hb.trans
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hm (by positivity)) hs)
      (by norm_num)))).trans_eq ?_
  ring

end
end
end Collisions.Levels
