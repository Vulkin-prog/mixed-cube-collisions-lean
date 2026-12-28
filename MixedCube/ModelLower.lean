module

public import MixedCube.PeriodSeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The lower half of Theorem 4.1 with an absolute constant -/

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

def LowerAt (p : ℕ) [NeZero p] (X Z U V : ℝ) (W Ψ : ℝ → ℂ) :=
  ∃ a b, Inputs U V a b ∧
    (1/512000)/eighth Z ≤ gowersNorm 3 (convolution p U V a b - Arc.original p X Z U V a b W Ψ) ∧
    (1/512000)/eighth Z ≤ gowersNorm 3 (convolution p U V a b - short p X Z U V a b Ψ)

theorem lower (hw : Arc.Windows W Ψ) (hg : 0 < γ) :
    ∀ᶠ X : ℝ in atTop, ∀ (p : ℕ) [NeZero p] (U V Z : ℝ),
      Room p X U V γ → 1 ≤ Z → Z ≤ X^sigmaStar γ → LowerAt p X Z U V W Ψ := by
  let δ : ℝ := 1/10
  have hd : 0 < δ := by unfold δ;norm_num
  filter_upwards [Mass.lemma_5_1 hw hd,first_eventually hw hd,
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop 256000),
    (tendsto_rpow_atTop hg).eventually (eventually_ge_atTop 4)] with
    X h₁ hs hD hU p _ U V Z h hz he
  obtain ⟨q,hq,hl,hr⟩ := Plane.bertrand (2*Z) (by linarith)
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨χ,hχ⟩ := exists_witness (q := q) (by exact_mod_cast (show 2 < (q:ℝ) by linarith))
  have hh : Quiet p q X Z (X^δ) Ψ (fun t => χ t) := by
    refine ⟨hD,hz,he.trans (Real.rpow_le_rpow_of_exponent_le h.size ?_),?_,h.lo,
      by linarith,by linarith,fun t => χ.norm_le_one _,hχ,hs p h.lo⟩
    · exact (min_le_right _ _).trans (by unfold δ;norm_num)
    rw [← Real.rpow_mul_natCast h.root_pos.le]
    norm_num [δ]
  have hi := multiplicative_inputs χ U V
  have hm := (h₁ p _ U V _ _ (h.ranges hi)).2.2
  obtain ⟨hb,hu,_⟩ := h.small_cut hz he
  have hc : Priced (input U V (multiplicative χ) (multiplicative χ)) W Z (X^δ) := by
    intro r hrr
    refine (hm Z hz (low_le hz hb) hu r hrr (fun _ => 100*Z)).trans
      (div_le_self (by have := h.root_pos;positivity) ?_)
    exact Real.one_le_sqrt.mpr (by exact_mod_cast (mem_Icc.mp hrr).1)
  exact ⟨_,_,hi,hh.lower_both hc hw (convolution_early h _ _) (main_test h (hU.trans h.left) χ)⟩

/-- Two-sided bounds, with the supremum expressed by a universal bound
and a pair of explicit witnesses that work simultaneously. -/
theorem theorem_4_1 (hw : Arc.Windows W Ψ) (hg : 0 < γ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (p : ℕ) [NeZero p] (U V Z : ℝ),
      Room p X U V γ → 1 ≤ Z → Z ≤ X^sigmaStar γ →
      UpperAt p X Z U V ε W Ψ ∧ LowerAt p X Z U V W Ψ := by
  filter_upwards [upper hw hg he,lower hw hg] with X hu hl p _ U V Z hr hz hb
  exact ⟨hu p U V Z hr hz hb,hl p U V Z hr hz hb⟩

end
end
end Collisions.ModelBound
