module

public import MixedCube.TrCollect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Monotonicity in the outer scale, including bounded initial intervals -/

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
    {q r c d a b i j k l m n p e o : ℕ} {a₁ a₂ : ℤ}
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
variable {ψ ψ₁ ψ₂ : ℝ → ℝ → ℕ → ℕ → ℝ} {β₁ β₂ : ℝ} {g₀ : ℝ → ℝ → ℝ}
open FreeNumerator (sum_pos_bound sieve_identity mu_bound split_factors sum_upto_mul upto_pos)
open FreeNumerator.Conduct (lift_sum twistI)
variable {v₃ : ι → ℂ} {b₁ : ι → ℕ} {u₁ : ι → ℕ → ℂ} {ψ₀ : ℕ → ℂ}
open ArithmeticFunction (moebius)
open Terms (Valid)
variable {E₀ : Terms ι} {G : ℕ → Terms ι}

theorem span_abs (j q d c : ℕ) (X : ℝ) :
    ∃ B : ℝ, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ X → divError j q d c s t ≤ B := by
  refine ⟨∑ n ∈ upto X, |divisor j n * gcdDelta q d c n|,?_⟩
  intro s t _ _ ht
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum_of_subset_of_nonneg
    (Ioc_subset_Ioc (Nat.zero_le _) (Nat.floor_mono ht)) (fun _ _ _ => abs_nonneg _))

theorem sup_div_nn (hx : 0 ≤ X) (j q d c : ℕ) :
    0 ≤ intervalSup X (divError j q d c) := by
  obtain ⟨_,h⟩ := span_abs j q d c X
  exact (abs_nonneg _).trans (le_intervalSup h le_rfl le_rfl hx)

theorem gcd_nn (hx : 0 ≤ X) (U : ℝ) (j q d : ℕ) : 0 ≤ gcdTotal j X U q d :=
  sum_nonneg fun c _ => sup_div_nn hx j q d c

theorem gcd_mono (hx : 0 ≤ X) (hy : X ≤ Y) (hu : U ≤ V) (j q d : ℕ) :
    gcdTotal j X U q d ≤ gcdTotal j Y V q d := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (class_mono hu)
    (fun c _ _ => sup_div_nn (hx.trans hy) j q d c))
  refine sum_le_sum fun c _ => ?_
  obtain ⟨_,h⟩ := span_abs j q d c Y
  exact intervalSup_le hx fun s t hs ht hu' => le_intervalSup h hs ht (hu'.trans hy)

theorem total_mono (hx : 0 ≤ X) (hy : X ≤ Y) (hl : 0 < η) (hr : 0 < ρ) (j : ℕ) :
    divisorTotal j X η ρ ≤ divisorTotal j Y η ρ := by
  have he : upto (level X η) ⊆ upto (level Y η) :=
    Ioc_subset_Ioc le_rfl (Nat.floor_mono (Real.rpow_le_rpow hx hy (by linarith)))
  have ht := Real.rpow_le_rpow hx hy hr.le
  refine le_trans (sum_le_sum (s:=upto (level X η)) fun q _ =>
    sum_le_sum (s:=q.divisors) fun d _ => gcd_mono hx hy ht j q d) ?_
  exact sum_le_sum_of_subset_of_nonneg he (fun q _ _ =>
    sum_nonneg fun d _ => gcd_nn (hx.trans hy) _ j q d)

end
end
end Collisions.Transfer
