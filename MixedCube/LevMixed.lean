module

public import MixedCube.LevKernelBlock
public import MixedCube.LevArchBill

/-! # A mixed Kloosterman estimate with a smooth modulus and two column bounds -/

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


def Priced (hN : 0 < N) (P Y : ℝ) (S : Finset ℕ) (α : ℕ → ℂ) (A : ℝ) :=
  ∀ s : ℝ, Ticket hN P Y (natCarrier S) (natCoefficient (scaled α s)) (A*(1+|s|)^4)

theorem Priced.flip (h : Priced hN P Y S (fun i => conj (α i)) A) (s : ℝ) :
    Ticket hN P Y (natCarrier S) (fun n => conj (natCoefficient (scaled α s) n))
      (A*(1+|s|)^4) := by
  have he : (fun n => conj (natCoefficient (scaled α s) n)) =
      natCoefficient (scaled (fun i => conj (α i)) (-s)) := congrArg natCoefficient (scaled_conj α s)
  rw [he]
  simpa only [abs_neg] using h (-s)

theorem Priced.signed (h : Priced hN P Y S (fun i => polar minus (α i)) A) (s : ℝ) :
    Ticket hN P Y (natCarrier S) (natCoefficient (fun i => polar minus (scaled α s i)))
      (A*(1+|s|)^4) := by
  cases minus
  · exact h s
  exact Priced.flip (α:=α) h s

theorem Arch.mixed (h : Arch u C P Q Y) (hv : 0 < v) (hu' : 1 < u) (hc : u.Coprime v)
    (hs : S ⊆ box P) (ht : T ⊆ box Q)
    (hi : Priced (Nat.mul_pos h.up hv) P Z S (fun i => polar minus (α i)) A)
    (hj : Priced (Nat.mul_pos h.up hv) Q W T (fun i => conj (β i)) E) :
    ‖block C u v minus S T α β‖ ≤
      Real.sqrt u * C * (totalCost Y Z W A E * toll) := by
  have hc' := h.cp
  have hp (i) (hi : i ∈ S) : 0 < i := by
    exact_mod_cast h.pp.trans ((mem_box h.pp.le).mp (hs hi)).1
  have hq (j) (hj : j ∈ T) : 0 < j := by
    exact_mod_cast h.qp.trans ((mem_box h.qp.le).mp (ht hj)).1
  have he (t : ℝ) :
      ‖integrand h hv minus S T α β t‖ ≤ totalCost Y Z W A E*((1+|t|)^12*‖den t‖) := by
    have hh := signed_geometry (hu:=h.up) (hv:=hv) hu' hc minus (hi.signed (α:=α) (rad t))
      (hj.flip (α:=β) (rad t)) hp hq (h.test t) h.one
    rw [integrand,norm_mul,norm_mul,pivot,unitPhase_norm,mul_one]
    exact (mul_le_mul_of_nonneg_left (hh.trans (h.estimate Z W A E t)) (norm_nonneg _)).trans_eq
      (by ring)
  rw [h.integral hv hs ht,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (norm_integral_le_of_norm_le (toll_int.const_mul (totalCost Y Z W A E))
    (Eventually.of_forall he)).trans_eq (integral_const_mul ..)

end
end
end Collisions.Levels
