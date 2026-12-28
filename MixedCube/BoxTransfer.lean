module

public import MixedCube.BoxZone
public import MixedCube.StripLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Full height and conductor transfer with explicit powers for both discarded and retained moduli -/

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


def InRange (P : Test) (X ε θ ω W : ℝ) :=
  ∀ (d : ℕ), d ∈ upto (X^(3*ω)) → ∀ (χ : DC d) (a : ℤ) (b : ℕ), Small (X^ω) a b →
    ∀ T R, Inner X ε θ ω T R → T ≤ W →
      ∑ m ∈ box R, common (twisted P χ) a b T m ≤ X^(1-11*ω)

theorem Balanced.lift (p : Balanced P X ε) (h : Zone X ε θ ω W Q)
    (h' : InRange P X ε θ ω W) :
    cost P (X^ω) W Q ≤ X^(1-ω/2) := by
  have he := h.pos
  have ht := h.positive
  have hp := h.xp
  have hq := h.qpos
  rcases le_total Q (X^(1/2-25*ω)) with hQ | hQ
  · exact (p.small_q h.toAmbient hq hQ h.height h.smallHeight
      (h.toAmbient.low h.low (by linarith)) _).trans (h.order (by linarith))
  have hd : 1 ≤ X^(3*ω) := Real.one_le_rpow h.one (by positivity)
  have hw : 0 ≤ W := (Real.rpow_nonneg hp.le _).trans h.low
  have hf : Family P (X^ω) (X^(3*ω)) W Q (X^(1-11*ω)) := by
    refine Family.of_common hd hq hw fun d hd χ a b hs R T hr hr' ht ht' =>
      h' d hd χ a b hs T R (h.inner hQ hr hr' ht) ht'
  have hu : X^ω * (X^ω)^2 ≤ X^(3*ω) :=
    (((h.pow ω).mul ((h.pow ω).nat 2 hp) hp).weaken h.one (by push_cast;linarith)).le
  have hb (q : ℕ) (hq' : q ∈ box Q) (c : ℕ) (hc : c.Coprime q) :
      ‖error P W q c‖ ≤ (1+(X^ε)^2)*((1+X^(1+8*ε)/Q)*X^(7*ε)) := by
    refine ((p.strip h.toAmbient).price (in_box hq') hc (by positivity) (by positivity) W).trans ?_
    have htau := h.tau_box hq.le h.max _ hq'
    have hqq := ((inside hq.le).mp hq').1
    unfold tau at *
    gcongr
  refine (hf.all_lifts (by positivity) hq.le (Real.one_le_rpow h.one ht.le) (by positivity)
    hu (by positivity) hb).trans ((add_le_add h.main h.rare).trans ?_)
  exact ((h.pair (h.pow _) (h.pow _)).weaken h.one (by rw [max_self];linarith)).le

theorem Balanced.lift_adjust (p : Balanced P X ε) (h : Zone X ε θ ω W Q)
    (h' : ∀ (d : ℕ), d ∈ upto (X^(3*ω)) → ∀ (χ : DC d) (a : ℤ) (b : ℕ), Small (X^ω) a b →
      ∀ T R, Inner X ε θ ω T R → T ≤ W → ∃ D, T ≤ D ∧ D ≤ X^(1/10:ℝ) ∧
        ∑ m ∈ box R, common (twisted P χ) a b D m ≤ X^(1-12*ω)) :
    cost P (X^ω) W Q ≤ X^(1-ω/2) := by
  refine p.lift h fun d hd χ a b hs T R hr ht => ?_
  obtain ⟨D,hd₁,hd₂,he⟩ := h' _ hd _ _ _ hs T R hr ht
  exact (p.twist χ).adjust h.toAmbient hr.qpos hr.max h.height h.smallHeight hr.low hd₁ hd₂ he

end
end
end Collisions.Progressions
