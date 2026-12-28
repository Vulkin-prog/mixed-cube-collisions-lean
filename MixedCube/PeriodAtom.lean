module

public import MixedCube.PeriodBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # An error estimate uniform in each conductor and ordinate -/

namespace Collisions.ModelBound
open Finset Real Complements Rows Plane Sampling.Cubes Spectrum Products Insertion Amplification Mellin Model Filter MeasureTheory Separate Shifts Mass Cube Rectangles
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

variable {γ σ u ρ : ℝ} [NeZero p] {G₁ G₂ : ZMod p → ℂ}

variable [NeZero q] [NeZero R] {χ : DirichletCharacter ℂ q}
    {v : ZMod q → ℂ} {τ₀ : ZMod R → ZMod p}

variable [Fact q.Prime]
namespace Quiet

variable (h : Quiet p q X Z D Ψ v)
include h

theorem quiet_atom [NeZero (levelOf s)] (hk : (levelOf s:ℝ) ≤ Z) (ht : |t| ≤ 100*Z) :
    ‖Peaks.test (observed p v) (atom p X Ψ s t)‖ ≤ D^6/X := by
  let w := gaussWave (lifted s)
  have he : Peaks.test (observed p v) (atom p X Ψ s t) =
      Peaks.test (joint p w v) (archTerm p X Ψ t) := by
    refine expect_congr rfl fun x _ => ?_
    rw [observed,atom,profile_wave,joint]
    unfold w
    ring
  have hw (z : ZMod (levelOf s)) : ‖w z‖ ≤ D := by
    refine (wave_bound _ _).trans ((gaussWave_cost _).trans (le_trans ?_ (hk.trans h.top)))
    apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    exact le_self_pow₀ (by exact_mod_cast NeZero.pos (levelOf s)) (by decide)
  have hd (x : ZMod p) :
      ‖archTerm p X Ψ t (x+1)-archTerm p X Ψ t x‖ ≤ D*((1+|t|)/X) := by
    simpa only [Separate.step,pow_one] using (h.regular t).control 1 le_rfl x
  rw [he]
  exact (shift_error (h.arch_early t) hd (by exact_mod_cast hk.trans_lt h.sep)
    (h.room hk) hw h.test h.zero).trans (h.error hk ht)

theorem slice_test {L : Set ℝ} (hl : MeasurableSet L) (hs : L ⊆ Mellin.window (100*Z))
    (hr : r ∈ Icc 1 ⌊Z⌋₊) (hd : d ∈ Icc 1 ⌊Z/r⌋₊)
    (hw : Continuous W) (Y : Series ι) :
    ‖Peaks.test (observed p v) (component p Y X (100*Z) W Ψ L r d)‖ ≤
      (∑ f ∈ group d, amount (100*Z) (weight Y W (100*Z) (r,f))) * (D^6/X) := by
  let E := {G : ZMod p → ℂ | ‖Peaks.test (observed p v) G‖ ≤ D^6/X}
  have hh : Peaks.Mixture E (∑ f ∈ group d, amount (100*Z) (weight Y W (100*Z) (r,f)))
      (component p Y X (100*Z) W Ψ L r d) := by
    refine Peaks.mixture_sum (group d) (fun f z => ∫ t in L,
      weight Y W (100*Z) (r,f) t * atom p X Ψ (r,f) t z) _ (fun f hf => ?_) le_rfl
    have hu := scale_integral (E := E) (weight_cont hw Y (100*Z) (r,f))
      (atom_cont (p := p) X Ψ (r,f)) hl hs zero_lt_one
    simp only [Complex.ofReal_one,inv_one,one_mul] at hu
    apply hu
    have hm := mem_group.mp hf
    subst d
    let _ : NeZero (levelOf (r,f)) :=
      ⟨(Nat.mul_pos (mem_Icc.mp hr).1 (mem_Icc.mp hd).1).ne'⟩
    exact fun t ht => h.quiet_atom ((Nat.le_floor_iff (zero_le_one.trans h.size)).mp
      (mem_Icc.mp (row_pos hr hd)).2) (mem_time.mp (hs ht))
  exact hh _ _ (by have := h.xpos;positivity) fun _ he => he

end Quiet

end
end
end Collisions.ModelBound
