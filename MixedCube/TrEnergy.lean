module

public import MixedCube.TrThin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The cost of deleting a sparse weight at all moduli -/

namespace Collisions.Transfer
open Finset Real Filter Progressions
open scoped Classical

@[expose] public section
noncomputable section

open scoped ComplexConjugate BigOperators Topology
open FreeNumerator (Segment Logs Scale box upto cover cover_mem cover_pos mem_box mem_upto card_box dyads)
open FreeNumerator.HB (Fn ones ones_at)
open FreeNumerator.Conduct (chiDelta)
open Complements.Central (tau Cover in_box)
open PrimeVariance (DC)
variable {ι κ : Type*} {S : Finset ι} {I J R₀ : Finset ℕ}
    {X Y Z H W Q A V U P M N R L K D F B E C ε θ ξ δ ω ν t s x y z μ η γ ρ σ τ₀ u v : ℝ}
    {q r c d a b i j k l m n p e h o : ℕ} {a₁ a₂ : ℤ}
    {f g f₁ f₂ g₁ g₂ : Fn} {α β : ℕ → ℂ}
    {T T₁ T₂ : Test} {w w' : ℝ × ℕ} {χ : DC q}
variable {a₀ b₀ : ι → Fn} {t₀ : ι → ℝ × ℕ} {u₀ v₀ : ι → ℝ} {S₁ : Finset (ι → ℝ × ℕ)}
variable {h₁ h₂ : ℕ} {S₂ S₃ : Finset ℕ}
    {B₁ B₂ D₁ D₂ E₁ E₂ : ℝ} {a₃ a₄ : ℤ} {F₀ G₀ : ℕ → ℝ}
variable {μ₀ η₀ ε₀ : ℝ}
variable {φ φ₁ φ₂ : ℝ → ℕ → ℕ → ℂ} {χ₁ χ₂ : DC q}
variable {v₁ v₂ : ι → ℝ} {a₁' : ι → Fn}
open FreeNumerator.HB (muSmall logWeight truncation row Slot)
open scoped ArithmeticFunction
open FreeNumerator.Conduct (pool mem_pool window in_window)
open DirichletCharacter (conductor conductor_one)
open FreeNumerator (delta)
open PrimeVariance.Mixed (SharpTwists centred pole)

theorem energy_sum (hx : Ambient X ε) (hy : 0 ≤ Y) (h : ∀ i, 0 ≤ F₀ i)
    (hf : ∀ i ∈ upto X, F₀ i ≤ W) :
    ∑ q ∈ upto Y, energy (upto X) F₀ q ≤
      (∑ i ∈ upto X, F₀ i)*(Y*W + X^ε*(∑ i ∈ upto X, F₀ i)) := by
  unfold energy
  rw [sum_comm,sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [sum_comm,mul_add,mul_sum,mul_sum,← sum_ite_eq_of_mem (upto X) i
    (fun _ => F₀ i * (Y*W)) hi,← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl]
    have hk : (((upto Y).filter fun q => i ≡ i [MOD q]).card:ℝ) ≤ Y :=
      (Nat.cast_le.mpr (card_le_card (filter_subset ..))).trans (FreeNumerator.upto_card hy)
    refine le_trans ?_ (le_add_of_nonneg_right
      (mul_nonneg (h i) (mul_nonneg (Real.rpow_nonneg hx.xp.le _) (h i))))
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hk (hf i hi) (h i) hy) (h i)
  simp only [he,ite_false,zero_add]
  rw [mul_left_comm (F₀ i)]
  exact mul_le_mul_of_nonneg_right (diff_size hx hi hj he) (mul_nonneg (h i) (h j))

theorem energy_cost (hx : Ambient X ε) (hy : 0 ≤ Y) (h : ∀ i, 0 ≤ F₀ i)
    (hf : ∀ i ∈ upto X, F₀ i ≤ W) :
    (∑ q ∈ upto Y, √(energy (upto X) F₀ q))^2 ≤
      Y*((∑ i ∈ upto X, F₀ i)*(Y*W + X^ε*(∑ i ∈ upto X, F₀ i))) := by
  have hn (q : ℕ) : 0 ≤ energy (upto X) F₀ q :=
    (sq_nonneg _).trans (energy_point h (Subset.refl _) q 0)
  have hc := sum_mul_sq_le_sq_mul_sq (upto Y) (fun _ => (1:ℝ))
    (fun q => √(energy (upto X) F₀ q))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,Real.sq_sqrt (hn _)] at hc
  exact hc.trans (mul_le_mul (FreeNumerator.upto_card hy) (energy_sum hx hy h hf)
    (sum_nonneg fun q _ => hn q) hy)

end
end
end Collisions.Transfer
