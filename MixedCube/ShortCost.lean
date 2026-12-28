module

public import MixedCube.LowSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # The square-root bound for the full additive expansion -/

namespace Collisions.Mass
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter MeasureTheory Separate Peaks Shifts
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

theorem first_eventually (hw : Arc.Windows W Ψ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (p : ℕ) [NeZero p], 4000*X ≤ p →
      ∀ t : ℝ, Sample X (X^ε) ((1+|t|)/X) 1 (archTerm p X Ψ t) := by
  obtain ⟨C,hC,hc⟩ := (bump_windows hw).finite 1
  filter_upwards [eventually_gt_atTop (136:ℝ),
    (tendsto_rpow_atTop he).eventually (eventually_ge_atTop C)] with X hx h p _ hp t
  exact (bump_windows hw).sample (by linarith) (by linarith) (by norm_num;linarith)
    (zero_le_one.trans (hC.trans h)) (fun j hj => (hc j hj).mono h) le_rfl

variable [NeZero p]
variable (h : Arc.Ranges p X B U V a b) (hC : Costs p X B C D W Ψ)
    (hS : ∀ t : ℝ, Sample X D ((1+|t|)/X) 1 (archTerm p X Ψ t))
include h hC hS


theorem short_cost (hz : 1 ≤ Z) (hb : Z ≤ B) (hu : Z^3 ≤ U) :
    Separate.cost (short p X Z U V a b Ψ) ≤ D^8*√Z := by
  have he : short p X Z U V a b Ψ =
      synthesis p (input U V a b) X Z (fun _ => 100*Z) W Ψ (keep Z) :=
    funext fun _ => (short_eq safe_constant hC.tests.flat le_rfl ..).symm
  have hD := hC.pos
  have hh : harmonicMass ⌊Z⌋₊ ≤ D :=
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono hb))
      (fun r _ _ => by positivity)).trans (harmonic_control h hC)
  rw [he]
  refine (cost_sum (Icc 1 ⌊Z⌋₊) (fun r x => ∑ d ∈ Icc 1 ⌊Z/r⌋₊,
    component p (input U V a b) X (100*Z) W Ψ (keep Z r d) r d x)).trans
      ((sum_le_sum fun r hr => row_cost h hC hS hz hb hu hr).trans ?_)
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ D^7 * √Z)).trans_eq (by ring)

end
end
end Collisions.Mass
