module

public import MixedCube.TrPsiSaving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A second moment for sparse nonnegative weights in arbitrary residue classes -/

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

/-- The diagonal is charged once per modulus, the rest to divisors of a difference. -/
def energy (I : Finset ℕ) (u : ℕ → ℝ) (q : ℕ) :=
  ∑ n ∈ I, ∑ m ∈ I, if n ≡ m [MOD q] then u n*u m else 0

theorem energy_point (h : ∀ i, 0 ≤ F₀ i) (hi : J ⊆ I) (q c : ℕ) :
    (∑ n ∈ slice J q c, F₀ n)^2 ≤ energy I F₀ q := by
  let R := slice J q c
  have hr : R ⊆ I := (filter_subset ..).trans hi
  rw [sq,sum_mul]
  have hp (m n : ℕ) : 0 ≤ (if n ≡ m [MOD q] then F₀ n*F₀ m else 0) := by
    split
    · exact mul_nonneg (h n) (h m)
    exact le_rfl
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun n =>
    ∑ m ∈ I, if n ≡ m [MOD q] then F₀ n*F₀ m else 0) hr
    (fun n _ _ => sum_nonneg fun m _ => hp m n))
  refine sum_le_sum fun n hn => ?_
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun m =>
    if n ≡ m [MOD q] then F₀ n*F₀ m else 0) hr (fun m _ _ => hp m n))
  exact le_of_eq (sum_congr rfl fun m hm =>
    (ite_eq_left ((mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm)).symm)

theorem diff_size (hx : Ambient X ε) (hn : n ∈ upto X) (hm : m ∈ upto X) (hne : n ≠ m) :
    (((upto Y).filter fun q => n ≡ m [MOD q]).card:ℝ) ≤ X^ε := by
  have aux {i j : ℕ} (h : i < j) (hj : j ∈ upto X) :
      (((upto Y).filter fun q => i ≡ j [MOD q]).card:ℝ) ≤ X^ε := by
    refine le_trans (b:=tau (j-i)) (Nat.cast_le.mpr <| card_le_card ?_) (hx.tau_bound ?_)
    · exact fun q h' => Nat.mem_divisors.mpr
        ⟨(Nat.modEq_iff_dvd' h.le).mp (mem_filter.mp h').2,by omega⟩
    exact (Nat.cast_le.mpr (Nat.sub_le ..)).trans
      (((mem_upto hx.xp.le).mp hj).2.trans (le_self_pow₀ hx.one (by decide)))
  rcases lt_or_gt_of_ne hne with h|h
  · exact aux h hm
  simpa only [Nat.ModEq.comm (a:=m)] using aux h hn

end
end
end Collisions.Transfer
