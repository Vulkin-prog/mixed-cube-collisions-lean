module

public import MixedCube.PeriodAtom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Total correlation bound and support of an arbitrary portion of the model -/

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

theorem test_sum (G : ZMod p → ℂ) (I : Finset ι) (V : ι → ZMod p → ℂ) :
    ‖Peaks.test G (fun x => ∑ i ∈ I, V i x)‖ ≤ ∑ i ∈ I, ‖Peaks.test G (V i)‖ := by
  simp only [Peaks.test,sum_mul,expect_sum_comm]
  exact norm_sum_le _ _

def Priced (Y : Series ι) (W : ℝ → ℂ) (Z D : ℝ) :=
  ∀ r ∈ Icc 1 ⌊Z⌋₊,
    (∑ d ∈ Icc 1 ⌊Z/r⌋₊, ∑ f ∈ group d, amount (100*Z) (weight Y W (100*Z) (r,f))) ≤ D


variable {E : ℕ → ℕ → Set ℝ}

variable [Fact q.Prime]
namespace Quiet

variable (h : Quiet p q X Z D Ψ v)
include h


omit [Fact q.Prime] in
theorem part_early (Y : Series ι) (W : ℝ → ℂ) (E : ℕ → ℕ → Set ℝ) :
    early (Mass.synthesis p Y X Z (fun _ => 100*Z) W Ψ E) := by
  intro x hx
  by_contra hn
  have he (t : ℝ) : archTerm p X Ψ t x = 0 := not_ne_iff.mp fun ht => hn (h.arch_early t x ht)
  exact hx (by simp [Mass.synthesis,component,atom,he])

theorem part_test (hc : Priced Y W Z D) (hw : Continuous W)
    (he : ∀ r ∈ Icc 1 ⌊Z⌋₊, ∀ d ∈ Icc 1 ⌊Z/r⌋₊,
      MeasurableSet (E r d) ∧ E r d ⊆ Mellin.window (100*Z)) :
    ‖Peaks.test (observed p v) (Mass.synthesis p Y X Z (fun _ => 100*Z) W Ψ E)‖ ≤ 1/256000 := by
  have hd := h.pos
  have hx := h.xpos
  refine (test_sum _ (Icc 1 ⌊Z⌋₊) (fun r x => ∑ d ∈ Icc 1 ⌊Z/r⌋₊,
    component p Y X (100*Z) W Ψ (E r d) r d x)).trans ?_
  refine (sum_le_sum (g := fun _ => D*(D^6/X)) fun r hr => ?_).trans ?_
  · refine (test_sum _ _ (fun d => component p Y X (100*Z) W Ψ (E r d) r d)).trans ?_
    refine (sum_le_sum fun d hd' => h.slice_test (he r hr d hd').1 (he r hr d hd').2
      hr hd' hw Y).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hc r hr) (by positivity)
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  refine (mul_le_mul_of_nonneg_right ((Nat.floor_le (zero_le_one.trans h.size)).trans h.top)
    (by positivity : 0 ≤ D*(D^6/X))).trans ?_
  rw [show D*(D*(D^6/X)) = D^8/X by ring,div_le_div_iff₀ hx (by norm_num),one_mul]
  exact le_trans (mul_le_mul_of_nonneg_left h.large (by positivity : 0 ≤ D^8))
    ((by ring : D^8*D = D^9).le.trans ((pow_le_pow_right₀ (h.size.trans h.top)
      (by decide : 9 ≤ 10)).trans h.dim))

end Quiet

end
end
end Collisions.ModelBound
