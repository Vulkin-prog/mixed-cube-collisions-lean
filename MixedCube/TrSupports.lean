module

public import MixedCube.TrTiling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A nonzero convolution coefficient comes from an actual tuple -/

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

theorem tuple (hn : (∏ i ∈ S, a₀ i) n ≠ 0) :
    ∃ b : ι → ℕ, (∏ i ∈ S, b i) = n ∧ ∀ i ∈ S, a₀ i (b i) ≠ 0 := by
  induction S using Finset.induction_on generalizing n with
  | empty =>
    rw [prod_empty,ArithmeticFunction.one_apply] at hn
    by_cases h : n = 1
    · exact ⟨fun _ => 1,by simp [h],by simp⟩
    exact (hn (ite_eq_right h)).elim
  | @insert i S hi ih =>
    rw [prod_insert hi] at hn
    obtain ⟨m,r,he,hm,hr⟩ := nz_factor hn
    obtain ⟨b,hb,hb'⟩ := ih hr
    refine ⟨Function.update b i m,?_,?_⟩
    · rw [prod_insert hi,Function.update_self,prod_update_of_notMem hi,hb,he]
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · simpa only [Function.update_self] using hm
    rw [Function.update_of_ne (show j ≠ i by rintro rfl;contradiction)]
    exact hb' j hj

variable [Fintype ι]

theorem tile_support (hh : 0 < h) (ht : t₀ ∈ grid ι X h) (hn : tile h t₀ a₀ n ≠ 0) :
    (volume t₀ ≤ n ∧ (n:ℝ) ≤ 2^Fintype.card ι * volume t₀) ∧
    ((n:ℝ) ≤ ceiling h t₀ ∧ ceiling h t₀ ≤ (1+1/(h:ℝ))^Fintype.card ι * n) := by
  obtain ⟨b,hb,hu⟩ := tuple (a₀:=fun i => portion h (t₀ i) (a₀ i)) (S:=univ) hn
  have ht' (i : ι) := (portion_nz (hu i (mem_univ i))).1
  have hs (i : ι) := scale_bound (grid_mem ht i) (ht' i)
  have he (i : ι) := top_bound hh (grid_mem ht i) (ht' i)
  have h₀ (i : ι) (_ : i ∈ (univ : Finset ι)) := zero_le_one.trans (one_scale (t₀ i))
  have h₁ (i : ι) (_ : i ∈ (univ : Finset ι)) := Nat.cast_nonneg (α:=ℝ) (b i)
  rw [← hb,Nat.cast_prod]
  refine ⟨⟨prod_le_prod₀ h₀ (fun i _ => (hs i).1),?_⟩,prod_le_prod₀ h₁ (fun i _ => (he i).1),?_⟩
  · simpa only [prod_mul_distrib,prod_const,card_univ,volume] using
      prod_le_prod₀ h₁ (fun i _ => (hs i).2)
  simpa only [prod_mul_distrib,prod_const,card_univ,ceiling] using
    prod_le_prod₀ (s:=univ) (fun i _ => (Nat.cast_nonneg _).trans (he i).1) (fun i _ => (he i).2)

end
end
end Collisions.Transfer
