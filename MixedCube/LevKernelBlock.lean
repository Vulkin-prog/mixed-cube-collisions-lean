module

public import MixedCube.LevArchSum

/-! # A dyadic Kloosterman block as a single Mellin integral -/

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


def block (C : ℝ) (u v : ℕ) (minus : Bool) (S T : Finset ℕ) (α β : ℕ → ℂ) :=
  ∑ m ∈ S, ∑ n ∈ T, (α m*β n)*kernel C u v (freq minus m) n

def integrand (h : Arch u C P Q Y) (hv : 0 < v) (minus : Bool) (S T : Finset ℕ)
    (α β : ℕ → ℂ) (t : ℝ) :=
  den t * pivot P Q t *
    ∑ m ∈ S, ∑ n ∈ T, ((scaled α (rad t) m * scaled β (rad t) n) *
      physical h.up hv (h.test t) h.one (freq minus m) n)

theorem Arch.integral (h : Arch u C P Q Y) (hv : 0 < v)
    (hs : S ⊆ box P) (ht : T ⊆ box Q) (minus : Bool) (α β : ℕ → ℂ) :
    block C u v minus S T α β =
      ((Real.sqrt u*C:ℝ):ℂ) * ∫ t : ℝ, integrand h hv minus S T α β t := by
  have he (m) (hm : m ∈ S) := (mem_box h.pp.le).mp (hs hm)
  have he' (n) (hn : n ∈ T) := (mem_box h.qp.le).mp (ht hn)
  have hf (m) (hm : m ∈ S) (n) (hn : n ∈ T) :
      Integrable (fun t => (α m*β n)*collection h hv m n minus t) :=
    (h.collect_int hv (by exact_mod_cast h.pp.trans (he m hm).1)
      (by exact_mod_cast h.qp.trans (he' n hn).1) minus).const_mul _
  have hh (t) : integrand h hv minus S T α β t =
      ∑ m ∈ S, ∑ n ∈ T, (α m*β n)*collection h hv m n minus t := by
    simp only [integrand,mul_sum]
    refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    unfold scaled collection center;ring
  simp_rw [hh]
  rw [integral_finsetSum _ (fun m hm => integrable_finsetSum _ (hf m hm)),mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [integral_finsetSum _ (hf m hm),mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [h.kernel_eq hv (he m hm).1.le (he m hm).2 (he' n hn).1.le (he' n hn).2,
    integral_const_mul,mul_left_comm]

end
end
end Collisions.Levels
