module

public import MixedCube.UniformBoxes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The divisor-bounded coefficients in the rectangular statement -/

namespace Collisions.Progressions
open Finset Real Filter Complements Sampling.Cubes
open scoped Classical

@[expose] public section
noncomputable section

open scoped BigOperators ComplexConjugate Topology
open PrimeVariance (DC)
open FreeNumerator (Segment Logs phase box upto denom den_pos den_dvd ray ch recPhase l2 Ksum
  freeMax highSet)
open FreeNumerator.Conduct (pool mem_pool project coef mem_pos complete chiDelta zeta)
open DirichletCharacter

variable {ι κ : Type*} {p q c d b₀ l₀ m₀ n₀ t₀ j k l r i w z f m n h D₀ : ℕ}
    {X Y M N U V Q S T B C K A W R Z ε θ δ L ξ η α β H D ρ : ℝ} {a b e : ℤ}
    {F G u v g : ℕ → ℂ} {I J : Finset ℕ} {χ ψ : DC q}
    {F₀ G₀ : ZMod p → ℂ} {s : Finset ι} {v₁ v₂ : ι → ℂ}

open Complements.Central
variable {b₁ d₁ t x₀ a₀ e₀ : ℕ} {x y : ℝ} {S₀ : Finset ℤ}
    {f₁ f₂ : ℕ → ℂ} {χ₁ χ₂ : DC d} {ψ₁ ψ₂ : DC m}

variable {P P' : Test} {v₀ : ℕ → ℕ} {u₀ : ι → ℕ}

variable {M₀ N₀ R₀ R₁ Y₀ Z₀ ξ₀ β₀ α₀ γ γ₀ : ℝ} {P₁ P₂ P₃ : Test}
  {t₁ t₂ t₃ z₁ z₂ ν μ ξ₁ σ ω ζ τ θ₀ ρ₀ s₁ s₂ : ℝ}

variable {r₁ r₂ r₃ r₄ r₅ r₆ : Side} {p p' p₁ p₂ p₃ p₄ p₀ p₅ : List Side}
    {k₀ l₁ : ℕ} {s₀ : ℝ}


def DivisorBox (Y C : ℝ) (k : ℕ) (p : List Side) :=
  totalPower p = 1 ∧ ∀ r ∈ p, 0 ≤ r.power ∧ r.set ⊆ box (Y^r.power) ∧
    (∀ i ∈ r.set, ‖r.coeff i‖ ≤ C*tau i^k) ∧
    (16/100 ≤ r.power → IntervalSide Y r)

theorem power_le_total (r : Side) (hr : r ∈ p) (h : ∀ a ∈ p, 0 ≤ a.power) :
    r.power ≤ totalPower p := by
  induction p with
  | nil => simp at hr
  | cons a p ih =>
    obtain ⟨ha,hp⟩ := List.forall_mem_cons.mp h
    rw [power_cons]
    rcases List.mem_cons.mp hr with rfl|hr
    · exact le_add_of_nonneg_right (power_nn hp)
    exact (ih hr hp).trans (le_add_of_nonneg_left ha)

theorem box_mild (he : 0 < ε) (C : ℝ) (k : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ p : List Side, DivisorBox Y C k p → Rectangle Y ε p := by
  let t := ε/((k:ℝ)+1)
  have ht : 0 < t := by unfold t;positivity
  filter_upwards [eventually_ge_atTop (2:ℝ),budget_eventually ht,
    (tendsto_rpow_atTop ht).eventually (eventually_ge_atTop C)] with Y hy hb hc p hp
  have hy' : 0 < Y := by linarith
  refine ⟨hp.1,fun r hr => ?_⟩
  obtain ⟨hpos,hs,hw,hf⟩ := hp.2 r hr
  refine ⟨hpos,⟨r.set,r.coeff,rfl,fun i hi => ?_⟩,hf⟩
  obtain ⟨hl,hu⟩ := (inside (by positivity : 0 ≤ Y^r.power)).mp (hs hi)
  have hh : Y^r.power ≤ Y := (Real.rpow_le_rpow_of_exponent_le hb.scale
    ((power_le_total r hr (fun a ha => (hp.2 a ha).1)).trans_eq hp.1)).trans_eq (Real.rpow_one _)
  have hh' : (i:ℝ) ≤ Y^20 :=
    (hu.trans (show 2*Y^r.power ≤ Y^2 by nlinarith)).trans
      (pow_le_pow_right₀ hb.scale (by decide))
  refine ⟨in_box (hs hi),hl.le,hu,(hw _ hi).trans ?_⟩
  have hv := (same hy' t).mul ((same hy' t).nat k hy') hy'
  refine (mul_le_mul hc (pow_le_pow_left₀ (Nat.cast_nonneg _) (hb.tau i hh') k)
    (by positivity) (by positivity)).trans (hv.weaken hb.scale ?_).le
  have he : t*((k:ℝ)+1) = ε := by unfold t;field_simp
  linarith

end
end
end Collisions.Progressions
