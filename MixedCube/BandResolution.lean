module

public import MixedCube.BandMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Regrouping a kernel with an arbitrary weight at each denominator -/

namespace Collisions.Mass
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter MeasureTheory
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance PrimeVariance.LargeSieve PrimeVariance.Height

variable {p R q d l r i j g k w z : ℕ} {x : ZMod p}
    {X M N U V Q S T B C K A Z ε θ δ L ξ η α β H D : ℝ} {a b : ℤ → ℂ}
    {F G : ZMod p → ℂ} {m n : ℤ} {ι : Type*} {I : Finset ℕ}
    {W Ψ : ℝ → ℂ} {c e : ℕ → ℂ} {s : Band} {f : Frequency}
    {Y : Series ι} {t u v y : ℝ} {J : ℕ} {P : Finset Frequency}

variable {τ Λ : ℕ → ℝ}


theorem row_icc (B : ℝ) (hr : 0 < r) :
    (Icc 1 ⌊B⌋₊).filter (fun d => r*d ≤ ⌊B⌋₊) = Icc 1 ⌊B/r⌋₊ := by
  ext d
  rw [mem_filter,mem_Icc,mem_Icc,← factor_floor hr]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(Nat.le_mul_of_pos_left d hr).trans h.2⟩,h.2⟩⟩

theorem row_pos (hr : r ∈ Icc 1 ⌊B⌋₊) (hd : d ∈ Icc 1 ⌊B/r⌋₊) :
    r*d ∈ Icc 1 ⌊B⌋₊ :=
  mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp hr).1 (mem_Icc.mp hd).1,
    (factor_floor (mem_Icc.mp hr).1).mpr (mem_Icc.mp hd).2⟩

theorem resolve_weight (B : ℝ) (z w : ℕ) (c : ℕ → ℂ) :
    (∑ k ∈ Icc 1 ⌊B⌋₊, ramanujan k z w*c k) =
    ∑ r ∈ Icc 1 ⌊B⌋₊, ∑ d ∈ Icc 1 ⌊B/r⌋₊, ∑ f ∈ group d, Model.packet (r,f) z w*c (r*d) := by
  calc
    _ = ∑ q ∈ Icc 1 ⌊B⌋₊, ∑ d ∈ q.divisors, (∑ ψ ∈ primitive d,
          projection q d ψ z w)*c q := by
      refine sum_congr rfl fun q hq => ?_
      let : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp hq).1⟩
      rw [ramanujan_conductor,sum_mul]
    _ = _ := by
      rw [sum_split_level]
      refine sum_congr rfl fun r hr => ?_
      rw [← sum_filter,row_icc _ (mem_Icc.mp hr).1]
      exact sum_congr rfl fun d hd => by rw [← projected_group (mem_Icc.mp hd).1,sum_mul]

theorem resolve_band (hr : 0 < s.1) (hw : Continuous W) (Y : Series ι) (T : ℝ) (z : ℕ) :
    (∫ t in Mellin.window T, weight Y W T s t * profile s z * additive (t*log z)) =
    ∑ i ∈ Y.support, Y.amount i/(Y.place i:ℂ) * Model.packet s z (Y.place i) *
      arch T W (log z-log (Y.place i)) := by
  have he (t : ℝ) : weight Y W T s t * profile s z * additive (t*log z) =
      ∑ i ∈ Y.support, Y.amount i/(Y.place i:ℂ)*Model.packet s z (Y.place i) *
        (W (t/T) * additive (t*(log z-log (Y.place i)))) := by
    rw [weight_score hr]
    simp only [spectral,mul_sum,sum_mul,slot_phase,Model.packet]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [integral_finsetSum]
  · exact sum_congr rfl fun _ _ => integral_const_mul ..
  intro i _
  apply Continuous.integrableOn_Icc
  unfold additive
  fun_prop

end
end
end Collisions.Mass
