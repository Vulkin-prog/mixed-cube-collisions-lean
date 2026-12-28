module

public import MixedCube.ProgressionMixture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Uniform resources for the two model moment estimates -/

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


structure Costs (p : ℕ) (X B C D : ℝ) (W Ψ : ℝ → ℂ) : Prop where
  large : 136 < X
  big : 10^24 ≤ D
  grid : gridCost ≤ D
  div : DivisorBound ⌊B⌋₊ D
  residue : ∀ x : ZMod p, (x.val.divisors.card:ℝ) ≤ D
  log : 1 + Real.log p ≤ D
  sup : ∀ t, ‖W t‖ ≤ D
  tests : Arc.Windows W Ψ
  uniform : valid p X B C Ψ
  fixed : 1 ≤ C
  bound : C ≤ D
  four : errorRate C 4 68 ≤ X
  eight : errorRate C 8 68 ≤ X

theorem Costs.one (c : Costs p X B C D W Ψ) : 1 ≤ D := c.fixed.trans c.bound

theorem Costs.pos (c : Costs p X B C D W Ψ) : 0 < D := zero_lt_one.trans_le c.one

theorem Costs.pay (c : Costs p X B C D W Ψ) : bill D D ≤ D^5 := by
  have := c.pos
  exact (mul_le_mul_of_nonneg_left c.grid (by positivity : 0 ≤ D*D^3)).trans_eq (by ring)

theorem cut_le (h : Arc.Ranges p X B U V a b) : B ≤ X :=
  le_trans (by simpa using pow_le_pow_right₀ h.size (by decide : 1 ≤ 6)) h.sixth

theorem cost_eventually (hw : Arc.Windows W Ψ) (he : 0 < ε) :
    ∃ C, ∀ᶠ X : ℝ in atTop, ∀ (p : ℕ) [NeZero p] (B U V : ℝ) (a b : ℤ → ℂ),
      Arc.Ranges p X B U V a b → Costs p X B C (X^ε) W Ψ := by
  obtain ⟨C,hC,hc⟩ := (bump_windows hw).finite 68
  obtain ⟨H,hH⟩ := hw.toTests.bound
  have ht := tendsto_rpow_atTop he
  refine ⟨C,?_⟩
  filter_upwards [Cube.eventual_setup he,ht.eventually (eventually_ge_atTop gridCost),
    ht.eventually (eventually_ge_atTop H),ht.eventually (eventually_ge_atTop C),
    eventually_ge_atTop (errorRate C 4 68),eventually_ge_atTop (errorRate C 8 68),
    eventually_gt_atTop (136:ℝ)] with X hh hg hH' hC' h₄ h₈ hx p _ B U V a b h
  have hs := hh U V p h.prod.symm (h.size.trans h.short) h.order h.lo h.hi
  have hb : Collisions.Budget X (X^ε) := by simpa only [h.prod] using hs.b
  refine ⟨hx,hs.big,hg,?_,?_,hs.log,fun t => (hH t).trans hH',hw,
    sample_valid hw hx h.lo h.size hC hc,hC,hC',h₄,h₈⟩
  · intro k hk
    have hu := (Nat.le_floor_iff (zero_le_one.trans h.size)).mp (mem_Icc.mp hk).2
    exact hb.tau _ ((hu.trans (cut_le h)).trans
      (by simpa using pow_le_pow_right₀ hb.scale (by decide : 1 ≤ 20)))
  intro z
  exact hs.b.tau _ ((show (z.val:ℝ) ≤ p by exact_mod_cast z.val_lt.le).trans hs.powers)

end
end
end Collisions.Mass
