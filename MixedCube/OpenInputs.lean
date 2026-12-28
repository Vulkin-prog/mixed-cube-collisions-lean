module

public import MixedCube.ChooseGroups
public import MixedCube.CentralGroups
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The two common-fraction estimates needed outside the central range -/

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


/-- Parameters for the two dispersion estimates, before decreasing the cutoff. -/
structure DispersionPlan (θ δ ξ ω : ℝ) : Prop where
  positive : 0 < ξ
  tiny : ξ ≤ 1/10^10
  gap : 10^5*ξ ≤ δ-θ
  height : 10^5*ω ≤ ξ

/-- Only one dyad, only one target. The two coefficients can be arbitrary. -/
def ShortEstimate (X ε θ ω ξ : ℝ) :=
  ∀ (T Q : ℝ), Inner X ε θ ω T Q →
  ∀ (a : ℤ) (b : ℕ), Small (X^ω) a b →
  ∀ t, 3/10000 ≤ t → t ≤ 165/1000 →
  ∀ M N F G, Near X ε (1-t) M → Near X ε t N → Point M (X^ε) F → Point N (X^ε) G →
    ∑ q ∈ box Q, common (pair M N F G) a b (X^ξ) q ≤ X^(1-12*ω)

/-- In this input the second interval is intact, except for one character of small modulus. -/
def AboveEstimate (X ε θ ω δ ξ : ℝ) :=
  ∀ (T Q : ℝ), Inner X ε θ ω T Q →
  ∀ (a : ℤ) (b : ℕ), Small (X^ω) a b →
  ∀ k l, SplitSize k l → 1/2+δ < k+l →
  ∀ U V N u v G, Near X ε k U → V = X^l → Near X ε (1-(k+l)) N →
    Point U (X^ε) u → Point N (X^ε) G →
    (∃ (d : ℕ) (χ : DC d) (J : Finset ℕ), d ∈ upto (X^(3*ω)) ∧ Segment V J ∧
      ∀ i, v i = if i ∈ J then χ i else 0) →
      ∑ q ∈ box Q, common (triangular U V N u v G) a b (X^ξ) q ≤ X^(1-12*ω)

theorem short_dyads (h : Zone X ε θ ω W Q) (hξ : ξ ≤ 1/10) (hw : W ≤ X^ξ)
    (hs : ShortEstimate X ε θ ω ξ)
    (hl : 3/10000 ≤ t₁) (hr : t₁ ≤ 165/1000) (hm : Near X ε (1-t₁) M) (hn : Near X ε t₁ N)
    (hf : Point M (X^ε) F) (hg : Point N (X^ε) G) :
    cost (pair M N F G) (X^ω) W Q ≤ X^(1-ω/2) := by
  have hp := pair_balanced h.toAmbient (t₁:=1-t₁) (by linarith) (by linarith) hm
    (by simpa using hn) hf hg
  refine hp.lift_adjust h ?_
  intro d _ χ a b ha T R hi ht
  refine ⟨X^ξ,ht.trans hw,h.order hξ,?_⟩
  rw [twist_pair]
  exact hs T R hi a b ha t₁ hl hr M N _ _ hm hn (through_point hf χ) (through_point hg χ)

end
end
end Collisions.Progressions
