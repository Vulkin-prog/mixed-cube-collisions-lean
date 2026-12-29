module

public import MixedCube.TrCell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Independent mesh coordinates and the exact Dirichlet convolution -/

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

theorem convolution_congr (hh : ∀ i : ι, ∀ n : ℕ, (n:ℝ) ≤ X → a₀ i n = b₀ i n)
    (hn : (n:ℝ) ≤ X) (S : Finset ι) :
    (∏ i ∈ S, a₀ i) n = (∏ i ∈ S, b₀ i) n := by
  induction S using Finset.induction_on generalizing n with
  | empty => rfl
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact FreeNumerator.HB.conv_eq (hh i) (fun _ h => ih h) hn

variable [Fintype ι]

def grid (ι : Type*) [Fintype ι] (X : ℝ) (h : ℕ) :=
  Fintype.piFinset (fun _ : ι => bins X h)

def tile (h : ℕ) (u : ι → ℝ × ℕ) (a : ι → Fn) :=
  ∏ i : ι, portion h (u i) (a i)

def volume (u : ι → ℝ × ℕ) := ∏ i : ι, scale (u i)
def ceiling (h : ℕ) (u : ι → ℝ × ℕ) := ∏ i : ι, top h (u i)

theorem grid_mem (ht : t₀ ∈ grid ι X h) (i : ι) : t₀ i ∈ bins X h :=
  Fintype.mem_piFinset.mp ht i

theorem grid_card (ι : Type*) [Fintype ι] (X : ℝ) (h : ℕ) :
    (grid ι X h).card = ((dyads X).card*(2*h+1))^Fintype.card ι := by
  rw [grid,Fintype.card_piFinset,prod_const,card_univ,bins,card_product,card_range]

theorem exact_tiles (h : ℕ) (a : ι → Fn) (hn : (n:ℝ) ≤ X) :
    (∏ i, a i) n = ∑ t ∈ grid ι X h, tile h t a n := by
  have hh (i : ι) (m : ℕ) (hm : (m:ℝ) ≤ X) := portion_sum h (a i) hm
  rw [← convolution_congr (a₀:=fun i => ∑ w ∈ bins X h, portion h w (a i)) hh hn univ]
  rw [prod_univ_sum (fun _ => bins X h) (fun i r => portion h r (a i)),_root_.sum_apply]
  rfl

end
end
end Collisions.Transfer
