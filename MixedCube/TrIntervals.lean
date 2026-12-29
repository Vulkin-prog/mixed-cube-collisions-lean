module

public import MixedCube.TrPi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Prime errors on real half-open intervals -/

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
variable {ψ ψ₁ ψ₂ : ℝ → ℝ → ℕ → ℕ → ℝ} {β₁ β₂ : ℝ} {g₀ : ℝ → ℝ → ℝ}

def cells (s t : ℝ) : Finset ℕ := Ioc ⌊s⌋₊ ⌊t⌋₊

theorem mem_cells (hs : 0 ≤ s) (ht : s ≤ t) :
    n ∈ cells s t ↔ s < (n:ℝ) ∧ (n:ℝ) ≤ t := by
  rw [cells,mem_Ioc,Nat.floor_lt hs,Nat.le_floor_iff (hs.trans ht)]

theorem cells_diff {V : Type*} [AddCommGroup V] (ht : s ≤ t) (u : ℕ → V) :
    ∑ n ∈ cells s t, u n = (∑ n ∈ upto t, u n) - ∑ n ∈ upto s, u n := by
  have he : cells s t = (upto t) \ (upto s) := by
    ext n
    refine Iff.trans ?_ Finset.mem_sdiff.symm
    simp only [cells,FreeNumerator.upto,mem_Ioc]
    omega
  rw [he]
  exact sum_sdiff_eq_sub (Ioc_subset_Ioc le_rfl (Nat.floor_mono ht))

def psiDiscrepancy (s t : ℝ) (q c : ℕ) :=
  |psi (cells s t) q c - (t-s)/q.totient|

def piDiscrepancy (s t : ℝ) (q c : ℕ) :=
  |(primeCount (slice (cells s t) q c):ℝ) - primeCount (cells s t)/q.totient|

def Prefix (φ : ℝ → ℕ → ℕ → ℂ) (ψ : ℝ → ℝ → ℕ → ℕ → ℝ) :=
  ∀ s t : ℝ, s ≤ t → ∀ q c : ℕ, ψ s t q c = ‖φ t q c - φ s q c‖

theorem psi_prefix : Prefix psiError psiDiscrepancy := by
  intro s t ht q c
  simp only [psiDiscrepancy,psiError,psi,slice,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,sum_filter]
  rw [cells_diff ht,sub_div,sub_sub_sub_comm]

theorem primeCount_sum (I : Finset ℕ) :
    (primeCount I:ℝ) = ∑ n ∈ I, if n.Prime then (1:ℝ) else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one];rfl

theorem pi_prefix : Prefix piError piDiscrepancy := by
  intro s t ht q c
  simp only [piDiscrepancy,piError,primeCount_sum,slice,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,sum_filter]
  rw [cells_diff ht,cells_diff ht,sub_div,sub_sub_sub_comm]

end
end
end Collisions.Transfer
