module

public import MixedCube.BandResolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # One character expansion for both smooth models -/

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

variable {E : ℕ → ℕ → Set ℝ}


def archTerm (p : ℕ) (X : ℝ) (Ψ : ℝ → ℂ) (t : ℝ) (z : ZMod p) :=
  Ψ (z.val/X) * additive (t * log z.val)

def atom (p : ℕ) (X : ℝ) (Ψ : ℝ → ℂ) (s : Band) (t : ℝ) (z : ZMod p) :=
  profile s z.val * archTerm p X Ψ t z

def component (p : ℕ) (Y : Series ι) (X T : ℝ) (W Ψ : ℝ → ℂ) (E : Set ℝ)
    (r d : ℕ) (z : ZMod p) :=
  ∑ f ∈ group d, ∫ t in E, weight Y W T (r,f) t * atom p X Ψ (r,f) t z

def synthesis (p : ℕ) (Y : Series ι) (X B : ℝ) (τ : ℕ → ℝ) (W Ψ : ℝ → ℂ)
    (E : ℕ → ℕ → Set ℝ) (z : ZMod p) :=
  ∑ r ∈ Icc 1 ⌊B⌋₊, ∑ d ∈ Icc 1 ⌊B/r⌋₊, component p Y X (τ (r*d)) W Ψ (E r d) r d z

def allTimes (τ : ℕ → ℝ) (r d : ℕ) := Mellin.window (τ (r*d))

theorem component_full (hr : 0 < r) (hw : Continuous W) (p : ℕ) (Y : Series ι)
    (X T : ℝ) (Ψ : ℝ → ℂ) (d : ℕ) (z : ZMod p) :
    component p Y X T W Ψ (Mellin.window T) r d z =
      Ψ (z.val/X) * ∑ i ∈ Y.support, Y.amount i/(Y.place i:ℂ) *
        ∑ f ∈ group d, Model.packet (r,f) z.val (Y.place i) *
          arch T W (log z.val-log (Y.place i)) := by
  have he (f : Frequency) (t : ℝ) : weight Y W T (r,f) t * atom p X Ψ (r,f) t z =
      Ψ (z.val/X) * (weight Y W T (r,f) t * profile (r,f) z.val * additive (t*log z.val)) := by
    unfold atom archTerm
    ring
  unfold component
  simp_rw [he,integral_const_mul,resolve_band (s := (r,_)) hr hw]
  rw [← mul_sum,sum_comm]
  simp only [mul_sum,mul_assoc]

theorem synthesis_full (hw : Continuous W) (Y : Series ι) (B X : ℝ)
    (τ : ℕ → ℝ) (Ψ : ℝ → ℂ) (x : ZMod p) :
    synthesis p Y X B τ W Ψ (allTimes τ) x = Arc.model Y ⌊B⌋₊ X τ W Ψ x.val := by
  unfold synthesis Arc.model
  simp_rw [allTimes,resolve_weight]
  rw [mul_sum]
  conv_rhs =>
    simp only [mul_sum]
    rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [component_full (mem_Icc.mp hr).1 hw]
  simp only [mul_sum]

theorem expansion_auxiliary (hw : Continuous W) (p : ℕ) (X B U V : ℝ) (a b : ℤ → ℂ) (Ψ : ℝ → ℂ) :
    Arc.auxiliary p X B U V a b W Ψ =
      synthesis p (input U V a b) X B (Arc.length B) W Ψ (allTimes (Arc.length B)) :=
  funext fun _ => (synthesis_full hw ..).symm

theorem expansion_original (hw : Continuous W) (p : ℕ) (X Z U V : ℝ) (a b : ℤ → ℂ) (Ψ : ℝ → ℂ) :
    Arc.original p X Z U V a b W Ψ =
      synthesis p (input U V a b) X Z (fun _ => 100*Z) W Ψ (allTimes (fun _ => 100*Z)) := by
  funext x
  rw [synthesis_full hw,Arc.model_eq]
  rfl

end
end
end Collisions.Mass
